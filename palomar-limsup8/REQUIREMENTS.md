# Palomar 提出要件とこのプロジェクトの対応

2026年11月30日に公開の提出手順、提出規格と検証ワークフローを照合した。プロジェクトはリポジトリ相対の `palomar-limsup8`。提出時に指定する版は、公開後にこのパスで完全事前検査を通った40桁のコミット SHA である。[提出手順](https://palomar-registry.org/how-to-submit)・[提出規格](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)・[申請側の仕様](https://submit.palomar-registry.org/llms.txt)

| 項目 | この一式での対応 |
|---|---|
| Lean と Lake | 最低版は v4.35.0-rc2。公式 v4.37.0-rc1 をプロジェクト直下に固定。Lake 設定は通常ファイルの `lakefile.toml` 一つで、`lake-manifest.json` を同梱する。 |
| 依存 | Mathlib は公式リポジトリの許可履歴または公式リリースタグで、Lean 版と固定依存を一致させる。この一式は公式 v4.37.0-rc1 の `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` とその8依存を使う。Challenge の直接 import は Mathlib の4ファイル。 |
| 全ソース | リポジトリ全体で全ての通常の Lean ソースに `module` を付ける。1ファイル10,000物理行まで。空行・コメントを数え、終端改行で余分な行を作らない。`.git`・`.lake` と外部固定 Git 依存は検査対象外。`.lean` の symlink は不可。`lakefile.lean` の例外はヘッダだけ。全149ソースで最大733行。 |
| Challenge | 上限1,000行かつ100 KiB、300行または32 KiB超で警告。この一式は54行・2,110バイト。2定義に本体を与え、4定理だけを `sorry` とした。 |
| Solution | Challenge と別のモジュールで、比較対象は同名・同型。許可公理は `propext`、`Classical.choice`、`Quot.sound`。解答側に `sorryAx`・独自公理・`native_decide` を含めない。 |
| Comparator | `comparator.json` は1 MiB以下。2モジュール、4定理、許可公理を指定。`definition_names` は本体を穴にした定義のためのリストなので空。具体的な `ET8.r` と `ET8.logRatioEight` の値は定理の型から辿られる。独立の2負例がそれぞれ不一致を検出する。 |
| カーネル | 公開用 JSON に `external_kernels` を書かない。ローカル試験のみスターターと同じ一時設定で NanoDa・con-ron を明示。公式検査は Lean と NanoDa を必須とし、con-ron の結果も記録する。 |

[許可ツールチェーン](https://github.com/PalomarRegistry/PalomarSubmission/blob/351a8fde2398f75215fc3e4ada37061d0ef4f151/toolchains.json)・[Mathlib のタグ](https://github.com/leanprover-community/mathlib4/tree/v4.37.0-rc1)・[Lean の Comparator](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/Check/Compare.lean)・[スターターの検査スクリプト](https://github.com/PalomarRegistry/PalomarTemplate/blob/2891de4c48955af824969a263d31b25e7a9a1406/scripts/verify-comparator.sh)

## 書誌とライセンス

- `formalization.yaml` は v0.4。UTF-8・256 KiB 以下の単一 mapping。重複キーと merge キーは不可。公開要旨は `project.description`、書誌は規格の `sources`。著者・保守者は人間の名義で、AI は `automation`・`review` に記録する。[規格](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
- 初出の主張を扱う場合と、既出の主張を独立に証明する場合は規格で区別される。今回は公開済みの自プロジェクト原稿を `formalizes`、Ding–Zhao 序論の特定の主張を `independently-proves` とした。したがって機械判定は `source-based`。証明の実体は提出リポジトリに収録する。D1 の追加内容と保留する優先権判断は要旨・書誌・適用範囲に明記した。
- 分類は公式コードを用いる。提出規格の範囲は arXiv 1～8件、MSC2020 0～8件。選択は `math.NT`、`11B13`、`11B34`。ライセンスの SPDX は入れ子のプロジェクトでもリポジトリ直下のライセンスファイルから検出される値に合わせる。既存の全文と宣言は Apache-2.0。[分類・メタデータ](formalization.yaml)・[ルートのライセンス](../LICENSE)

## 完全事前検査

公開された同じコミットで公式再利用ワークフローを `mode: full`、`execution_profile: palomar-standard-v1` で実行する。`uses` と `pipeline_commit` は同一の完全な検証器 SHA。手動ワークフローで `project_path = palomar-limsup8` を選ぶと、Comparator 設定とメタデータもこのパスに解決される。成果物の機械レポートが `status: pass` であることと、対象 SHA・プロジェクトパスを確認する。[公式手順](https://submit.palomar-registry.org/llms.txt)・[検証プロファイル](https://github.com/PalomarRegistry/PalomarSubmission/blob/351a8fde2398f75215fc3e4ada37061d0ef4f151/verification-profile.json)
