#!/usr/bin/env python3
"""一度書いて、長く回す: 掃引の実行器。

考え方: AI（Codex・主任）がトークンを使うのは「掃引を書く」「SUMMARY.md を読んで次を決める」ときだけ。
間の計算は、この実行器が空いているコアで何時間でも回す（トークン 0）。

掃引の書き方: <掃引フォルダ>/sweep.py に次の3つを定義する。
  tasks() -> [{"id": "...", ...}, ...]              独立に回せる単位（並列の単位）
  run_task(task, wd, deadline, stop) -> dict         wd は tasks/<id>/。途中経過は wd に自分で書き、再開できるようにする。
                                                     stop() が True になったら早めに返す（{"complete": False}）。
  summarize(sweep_dir) -> (表の Markdown, 警報のリスト, 驚きのリスト)
                                                     いつ呼ばれても途中経過から作れること。短く（AI が読むのはここだけ）。

使い方:
  ../../.venv/bin/python -I run_longrun.py <掃引フォルダ> [--workers 3] [--hours 12]
  ../../.venv/bin/python -I run_longrun.py <掃引フォルダ> --summary     # 要約だけ作り直す
  止める: touch <掃引フォルダ>/STOP（実行中の計算は区切りで止まり、次回は続きから）
出力: <掃引フォルダ>/SUMMARY.md（60秒ごとに更新）、results.jsonl（タスクごとの最終結果）、tasks/<id>/（生データ）。
"""
import argparse
import importlib.util
import json
import multiprocessing as mp
import os
import time
import traceback
from pathlib import Path


def load(sweep_dir):
    spec = importlib.util.spec_from_file_location("sweep_mod", Path(sweep_dir) / "sweep.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _stop_fn(sweep_dir, deadline):
    stopfile = Path(sweep_dir) / "STOP"
    return lambda: stopfile.exists() or time.time() > deadline


def worker(sweep_dir, task, deadline):
    try:
        os.nice(10)                     # Lean など他の作業に譲る
    except OSError:
        pass
    mod = load(sweep_dir)
    wd = Path(sweep_dir) / "tasks" / task["id"]
    wd.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    try:
        res, status = mod.run_task(task, wd, deadline, _stop_fn(sweep_dir, deadline)), "ok"
    except Exception:
        res, status = {"complete": False, "error": traceback.format_exc()[-3000:]}, "error"
    return {"id": task["id"], "status": status, "sec": round(time.time() - t0),
            "finished": time.strftime("%F %T"), "result": res}


def done_ids(sweep_dir):
    p = Path(sweep_dir) / "results.jsonl"
    ids = set()
    if p.exists():
        for line in p.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r["status"] == "ok" and r["result"].get("complete"):
                    ids.add(r["id"])
    return ids


def write_summary(sweep_dir, header):
    mod = load(sweep_dir)
    try:
        table, alarms, notes = mod.summarize(sweep_dir)
    except Exception:
        table, alarms, notes = "（要約の作成に失敗）\n```\n" + traceback.format_exc()[-1500:] + "\n```", [], []
    errs = []
    p = Path(sweep_dir) / "results.jsonl"
    if p.exists():
        for line in p.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                if r["status"] == "error":
                    errs.append(f"- {r['id']}: " + r["result"].get("error", "").strip().splitlines()[-1][:300])
    body = [f"# 要約（{time.strftime('%F %H:%M')} JST 時点）", "", header, ""]
    if alarms:
        body += ["## 警報", *[f"- {a}" for a in alarms], ""]
    body += ["## 表", table, ""]
    if notes:
        body += ["## 驚き・目立つ点（AI はまずここを見る）", *[f"- {n}" for n in notes], ""]
    if errs:
        body += ["## 実行時エラー", *errs, ""]
    (Path(sweep_dir) / "SUMMARY.md").write_text("\n".join(body))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sweep_dir")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--hours", type=float, default=12)
    ap.add_argument("--summary", action="store_true")
    a = ap.parse_args()
    sd = str(Path(a.sweep_dir).resolve())
    if a.summary:
        write_summary(sd, "（要約のみ再作成）")
        return
    (Path(sd) / "STOP").unlink(missing_ok=True)
    deadline = time.time() + a.hours * 3600
    mod = load(sd)
    todo = [t for t in mod.tasks() if t["id"] not in done_ids(sd)]
    started = time.strftime("%F %H:%M")
    header = (f"状態: 実行中（開始 {started}、締切 {time.strftime('%F %H:%M', time.localtime(deadline))}、"
              f"並列 {a.workers}、残りタスク {len(todo)}）。pid {os.getpid()}")
    write_summary(sd, header)
    ctx = mp.get_context("spawn")
    with ctx.Pool(a.workers, maxtasksperchild=1) as pool:
        pending = [pool.apply_async(worker, (sd, t, deadline)) for t in todo]
        while pending:
            time.sleep(60)
            still = []
            for job in pending:
                if job.ready():
                    rec = job.get()
                    with (Path(sd) / "results.jsonl").open("a") as f:
                        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
                else:
                    still.append(job)
            pending = still
            left = len(pending)
            header = (f"状態: 実行中（開始 {started}、締切 {time.strftime('%F %H:%M', time.localtime(deadline))}、"
                      f"並列 {a.workers}、未完了タスク {left}）。pid {os.getpid()}")
            write_summary(sd, header)
    stopped = (Path(sd) / "STOP").exists() or time.time() > deadline
    write_summary(sd, f"状態: {'中断（STOP か締切）。同じコマンドで続きから' if stopped else '完了'}（{time.strftime('%F %H:%M')}）。")


if __name__ == "__main__":
    main()
