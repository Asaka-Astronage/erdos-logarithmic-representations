# Nonnegative prefixes under a global ordered cap

Require each target from 1 through $N$ to have a representation by nonnegative integers, and bound ordered multiplicity (diagonal once) on every sum. Covering 1 forces both 0 and 1 to be present. Independent depth-first enumeration returns last feasible endpoints 4, 10, 45 and 59 for caps 2, 3, 4 and 5. At cap five the profile visits 33,595 nodes. These values were already recorded in the all-sum enumeration. The exact value at cap six is 272 in that earlier work. [Existing endpoint table](../../exhaustion/README.md) · [Cap-five enumeration](dfs_profile-5-results.txt)

The note gives elementary, weaker counting upper bounds 7 and 83 at caps two and three, the threshold $\sqrt{8/\pi}$ for the quadratic size-profile argument, and explicit fractional weights whose ordered convolution with the diagonal adjustment stays at most $9/4$ at all endpoints. Fractional witnesses explain why that relaxation cannot recover the exact integer endpoints. The asymptotic statements are author paper arguments without recorded separate ChatGPT review, Lean proof or individual A/B/C grade. The assertions about the searches are reproducible finite calculations. [Derivations](counting.md) · [Borwein, Choi and Chu](https://www.sfu.ca/~schoia/paper/erdos.pdf)

~~~sh
python3 -B dfs_prefix.py 5
python3 -B dfs_profile.py 5
python3 -B formula_bounds.py
python3 -B frac_relax.py
python3 -B profile_bound.py
python3 -B dense_b22.py
~~~
