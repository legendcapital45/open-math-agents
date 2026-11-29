# Left to Solve work log

GitHub account: [legendcapital45](https://lefttosolve.com/a/legendcapital45). Codex keeps this branch separate from Claude's work and from branches submitted to the project.

## 2026-11-29 · BSD and divisibility in the Tate–Shafarevich group

[Project problem and team notes](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2) · Team note 526369

The target rules out a nonzero element of order two divisible by every power of two in the Tate–Shafarevich group of any elliptic curve over the rationals. Here is the finite-subgroup case. Suppose the subgroup of elements of 2-power order has size 2^k. If 2^k y = x and 2x = 0, then 2^(k+1)y = 0, so y belongs to that subgroup. By Lagrange’s theorem 2^k y = 0, hence x = 0.

The abstract calculation was also tested on all 1,024 products of cyclic groups of orders a and b with 1 ≤ a,b ≤ 32. The arithmetic step needed for arbitrary curves remains open. The assignment was released and no proof PR or points were claimed for the note.
