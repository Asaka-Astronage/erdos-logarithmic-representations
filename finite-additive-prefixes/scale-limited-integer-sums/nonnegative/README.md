# Nonnegative prefixes under a global ordered cap

Require each target from 1 through $N$ to have a representation by nonnegative integers, and bound ordered multiplicity (diagonal once) on every sum. Covering 1 forces both 0 and 1 to be present. Independent depth-first enumeration returns last feasible endpoints 4, 10, 45 and 59 for caps 2, 3, 4 and 5. At cap five the profile visits 33,595 nodes. These values were already recorded in the all-sum enumeration. The exact value at cap six is 272 in that earlier work. [Existing endpoint table](../../exhaustion/README.md) · [Cap-five enumeration](dfs_profile-5-results.txt)

Grekos, Haddad, Helou and Pihko already report all four values as the breakpoints of their all-sum function in §6.5. The DFS and the separate SAT encoding reverify these values. Checked LRAT proofs certify the four infeasible successor lengths and uniqueness of the four feasible endpoint sets. Internal ChatGPT review accepted the counting lemma and sharpened the elementary upper bounds to 4 and 64 for caps two and three. The square-root threshold concerns the leading term of that count. The fractional example bounds the scope of arguments valid after real relaxation. No Lean proof or separate A/B/C grade is recorded. [Corrected derivations and original references](counting.md) · [SAT witnesses and checked certificates](sat-certificates/README.md)

~~~sh
python3 -B dfs_prefix.py 5
python3 -B dfs_profile.py 5
python3 -B formula_bounds.py
python3 -B frac_relax.py
python3 -B profile_bound.py
python3 -B dense_b22.py
~~~
