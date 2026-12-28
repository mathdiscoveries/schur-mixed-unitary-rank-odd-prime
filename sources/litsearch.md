# Prior work

The searches are dated 15 December 2026. They covered arXiv, OpenAlex (with the 35 works that cite
arXiv:2003.14405), zbMATH Open, Google Scholar, CORE, Zenodo, DataCite, HAL, OEIS, Hexagon, Europe PMC,
Stack Exchange and parts of GitHub. Semantic Scholar and DBLP gave no usable answer. Books and articles
without an open copy were not searched. Neither the family p² - 2p + 2 nor the p = 3 formula
6 - max(μ_1, μ_2) was found in these searches.

| Work | What it contains | How it bears on the target |
|---|---|---|
| M. Girard, D. Leung, J. Levick, C.-K. Li, V. Paulsen, Y. T. Poon, J. Watrous, *On the mixed-unitary rank of quantum channels*, Commun. Math. Phys. 394 (2022), 919-951, arXiv:2003.14405 | Upper bounds N ≤ r² - s + 1 (Theorem 3) and N ≤ r² - r + 1 (Corollary 4). Proposition 12: for a Schur channel the mixed-unitary rank is the toroidal rank. Examples 10, 16 and 17 have N = 2r - 2. | Statement 1 is Proposition 12, for each length. The examples are linear in r. |
| U. Haagerup, *Cyclic p-roots of prime length p and related complex Hadamard matrices*, arXiv:0803.2629 (2008) | Theorem 3.5: for every prime p there are finitely many cyclic p-roots (p. 11). Theorem 6.4 counts them with multiplicity, C(2p-2, p-1) (p. 23). Section 1 recounts Björck's bijection with bi-unimodular sequences. | The one cited result behind statement 6. |
| Z. He, *Nonsaturation of the mixed-unitary rank bound*, doi:10.5281/zenodo.25145439 (2026) | N ≤ r² - r for every r ≥ 2. It leaves the best bound in r alone open. | The upper end of the window above statement 6. |
| J. McBee, *The complex cut body on four labels*, doi:10.5281/zenodo.25158062 (2026) | Every 4 x 4 toroidal correlation matrix has toroidal rank at most 4. | No 4 x 4 matrix can give statement 5. |
| L. Sinjorgo, R. Sotirov, M. F. Anjos, *Cuts and semidefinite liftings for the complex cut polytope*, arXiv:2402.04731 (2024) | Valid inequalities and semidefinite liftings for the convex hull of the matrices x x* with x unimodular. | Same convex body, no bound on toroidal rank in terms of matrix rank. |
| facebookresearch/atlas-lean#45897 (2026) | A Lean 4 pull request for Theorem 3 of arXiv:2003.14405. | The upper bound only. |
| the-omega-institute/trureturing-requests#1779 (2026) | Graph Schur channels with r = 3 and N = 4. Their k-fold tensor powers have r = 3^k and N = 4^k. | Growth r^(log_3 4), below quadratic. |
| Kang Kyunglim, *ZS-M77: Gap-Constrained Mass Cycles, Unitary Flattening, and Mixed-Unitary Rank* (2026) | A qutrit channel, not a Schur channel, with r = 5 and N = 9. | Under `CyclicPRootFinite 5` (Haagerup, Theorem 3.5), Statement 6 gives N = 17 at r = 5. |
| I. D. Ivanović, *Geometrical description of quantal state determination*, J. Phys. A 14 (1981), 3241-3245, doi:10.1088/0305-4470/14/12/019 | Mutually unbiased bases in prime dimension. Cited through arXiv:2003.14405. | Source of the vectors v_{t,j}. |
| W. K. Wootters, B. D. Fields, *Optimal state-determination by mutually unbiased measurements*, Ann. Phys. 191 (1989), 363-381, doi:10.1016/0003-4916(89)90322-9 | Mutually unbiased bases in prime-power dimension. Cited through arXiv:2003.14405. | Background for the vectors v_{t,j}. |
| I. Bengtsson, Å. Ericsson, *Mutually Unbiased Bases and The Complementarity Polytope*, arXiv:quant-ph/0410120 (2004) | Mutually unbiased bases give mutually orthogonal simplices among unit-trace Hermitian matrices. | Explains the dimension in statement 3. |
| G. Björck, *Functions of modulus 1 on Z_n whose Fourier transforms have constant modulus, and "cyclic n-roots"*, NATO ASI Ser. C 315 (1990), 131-140, doi:10.1007/978-94-009-0665-5_10 | Cyclic n-roots and the ratio map. Cited through arXiv:0803.2629. | The ratio map in the proof of statement 6. |
| G. Björck, R. Fröberg, *A faster way to count the solutions of inhomogeneous systems of algebraic equations, with applications to cyclic n-roots*, J. Symbolic Comput. 12 (1991), 329-336, doi:10.1016/S0747-7171(08)80153-8 | Counts of cyclic n-roots for small n. Cited through arXiv:0803.2629. | Background. |
| J. Backelin, *Square multiples n give infinitely many cyclic n-roots*, Reports, Matematiska Institutionen, Stockholms Universitet, No. 8 (1989) | Infinitely many cyclic n-roots when a square larger than 1 divides n. Original not read. | Shows that finiteness fails at n = 4. |
| H. Führ, Z. Rzeszotnik, *On biunimodular vectors for unitary matrices*, arXiv:1506.06738 (2015) | Bi-unimodular vectors for general unitary matrices. | Background. |
| M. Cárdenes Wuttig, J. Tindall, *Using topology to reveal all mutually unbiased bases in dimension six*, arXiv:2611.06917 (2026) | A computer-assisted classification of sets of mutually unbiased bases in dimension six. | Background. |
