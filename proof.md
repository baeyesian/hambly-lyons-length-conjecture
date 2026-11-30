# Proof: the Poisson averages of the normalized signature norms recover the reduced length

This document gives a human-readable proof of the theorem formalized in
`HamblyLyonsPoissonLength/Main.lean`. It follows the structure of the Lean development: each
section names the Lean theorem it corresponds to (all in the namespace `HamblyLyonsPoissonLength`,
statements in `HamblyLyonsPoissonLength/Thm/`, proofs in `HamblyLyonsPoissonLength/Proof/`).
Sections 1–8 prove the main theorem. Section 9 remarks on alternative routes, and Section 10 proves
the $k$-th-root form (`HamblyLyons.limsup_root_length`, `HamblyLyons.root_length_injective`,
`HamblyLyons.root_length`).

## 0. Setting and definitions

Throughout, $d \ge 0$ is an integer, $\mathbb R^d$ carries the Euclidean norm, and $T = [0,1]$.

**Paths.** A *path* is a map $\gamma : \mathbb R \to \mathbb R^d$ that is continuous on $T$ and of
bounded variation on $T$ (`BVPath`). Its values outside $T$ play no role. Its *length* is its
1-variation on $T$,
$$\operatorname{length}(\gamma)=\sup_{0\le u_0\le\cdots\le u_n\le 1}\ \sum_{i<n}|\gamma(u_{i+1})-\gamma(u_i)|
\qquad(\texttt{length}).$$

**Signature.** For $k,n \ge 0$ and a word $w = (w_0,\dots,w_{k-1}) \in \{1,\dots,d\}^k$, the
ordered Riemann–Stieltjes sum on the uniform partition of $T$ into $n+1$ cells is
$$\Sigma_n^w(\gamma)=\sum_{0\le j_0<j_1<\cdots<j_{k-1}\le n}\ \prod_{i<k}\Bigl(\gamma^{w_i}\bigl(\tfrac{j_i+1}{n+1}\bigr)-\gamma^{w_i}\bigl(\tfrac{j_i}{n+1}\bigr)\Bigr)
\qquad(\texttt{signatureSum}),$$
and the degree-$k$ signature of $\gamma$ is the tensor $S_k(\gamma) \in (\mathbb R^d)^{\otimes k}$ with
coordinates $S_k(\gamma)^w = \lim_{n\to\infty}\Sigma_n^w(\gamma)$ (`signature`). Section 1 proves
that the limit exists (`Root_SignatureSumTendsto`) and that it is the iterated Stieltjes integral
$\int_{0<u_1<\cdots<u_k\le1} d\gamma^{w_0}_{u_1}\cdots d\gamma^{w_{k-1}}_{u_k}$
(`HamblyLyons.signature_eq_iterated_stieltjes`). $S_0 = 1$.
Two paths have the *same signature* if $S_k(\gamma) = S_k(\eta)$ for every $k$ (`SameSignature`).

**The norm of Hambly–Lyons, Definition 3.12.** Let $A = \operatorname{End}(\mathbb R^{d+1})$ with the
Euclidean operator norm. For $F_1,\dots,F_k \in \operatorname{Hom}(\mathbb R^d, A)$ let
$F_1\otimes\cdots\otimes F_k$ be the linear map $(\mathbb R^d)^{\otimes k}\to A$ with
$v_1\otimes\cdots\otimes v_k \mapsto F_1(v_1)\cdots F_k(v_k)$, and
$$\|x\|_{\to A}=\sup\bigl\{\|(F_1\otimes\cdots\otimes F_k)(x)\|_A : \|F_i\|=1\bigr\}\qquad(\texttt{algebraTensorNorm}).$$

**The sequence $b_k$ and the Poisson average.**
$$b_0=1,\qquad b_k=k!\,\|S_k(\gamma)\|_{\to A}\ (k\ge1),\qquad
B(\alpha)=\sum_{k\ge0}\frac{\alpha^k}{k!}b_k,\qquad C_\alpha=e^{-\alpha}B(\alpha)$$
(`b`, `exponentialAverage`, `poissonAverage`).

**Shortest representatives.** $\eta$ is a *shortest representative* of $\gamma$
(`IsReducedRepresentative γ η`) if $\eta$ has the same signature as $\gamma$ and
$\operatorname{length}(\eta) \le \operatorname{length}(\zeta)$ for every path $\zeta$ with the same
signature as $\gamma$; that is, $\eta$ minimizes length in the signature class of $\gamma$. By
Hambly–Lyons [HL, Corollary 1.6] every path of bounded variation has a unique shortest
representative. Corollary 1.6 calls it the reduced path, and p. 143 the tree-reduced path
$\tilde\gamma$. Its proof, p. 167, gives uniqueness up to reparametrization, and the translation
invariance of the signature adds the translation qualifier. That existence theorem is not
formalized. The hypothesis is satisfiable: the level-one signature is the increment
(`HamblyLyons.signature_one`), so every path with the signature of $\gamma$ has length at least
$|\gamma(1)-\gamma(0)|$ (`HamblyLyons.norm_increment_le_length`), and a straight segment is its own
shortest representative (`HamblyLyons.segment_isReducedRepresentative`).

**Auxiliary scalar sequence** (used only inside the proof). For
$\ell_1,\dots,\ell_k \in (\mathbb R^d)^*$ write
$\langle x,\ell_1\otimes\cdots\otimes\ell_k\rangle=\sum_w x^w\prod_i\ell_i(e_{w_i})$
(`scalarEvaluation`) and let
$$\|x\|_\varepsilon=\sup\{|\langle x,\ell_1\otimes\cdots\otimes\ell_k\rangle| : \|\ell_i\|\le1\}
\qquad(\texttt{scalarTensorNorm}),$$
the injective tensor norm, and $c_0=1$, $c_k=k!\,\|S_k(\gamma)\|_\varepsilon$ (`c`).

## Theorem

> **Theorem** (`HamblyLyons.poisson_length`, proved as `Root`). Let $\gamma$ be a path and $\eta$ a
> shortest representative of $\gamma$. Then
> $$\lim_{\alpha\to+\infty}\Bigl(1+\frac{\log C_\alpha}{\alpha}\Bigr)=\operatorname{length}(\eta).$$

Write $L = \operatorname{length}(\eta)$ throughout.

The proof has six inputs, assembled in Section 8:

| Input | Statement | Lean theorem |
|---|---|---|
| Signature exists | $\Sigma^w_n(\gamma)\to S_k(\gamma)^w$ | `Root_SignatureSumTendsto` |
| Upper bound | $b_k(\gamma) \le \operatorname{length}(\gamma)^k$ | `Root_BLeLengthPow` |
| Comparison | $c_k \le b_k$ | `Root_CLeB` |
| Supermultiplicativity | $c_pc_q \le c_{p+q}$ | `Root_CSupermultiplicative` |
| Sharp growth | $\limsup_k c_k^{1/k} = L$ | `Root_ScalarGrowth` |
| Tauberian step | growth of $c$ gives the lower bound for $\log B(\alpha)/\alpha$ | `Root_ExponentialAverageLowerBound` |

Sections 1–4 prove the first four inputs. The sharp-growth theorem is the heart of the proof;
Sections 5–7 split it into a tree of lemmas. Section 8 proves the Tauberian step and assembles the
theorem.

## 1. The ordered sums converge (`Root_SignatureSumTendsto`)

This section shows that the signature is a genuine limit. The limit arguments of Sections 4 and 7
rest on it.

> **Lemma 1.** For every path $\gamma$, $k$ and word $w$ of length $k$,
> $\Sigma_n^w(\gamma)\to S_k(\gamma)^w$ as $n\to\infty$.

*Coordinate measures.* Fix a coordinate $a$. The function $f(t)=\gamma^a(\pi(t))$, where $\pi$ is the
projection of $\mathbb R$ onto $[0,1]$, is continuous and of bounded variation on $\mathbb R$, so it has
a Stieltjes signed measure; let $\mu_a^+,\mu_a^-$ be its Jordan decomposition. These are finite
positive measures, and by continuity of $f$,
$$\gamma^a(t)-\gamma^a(s)=\mu_a^+((s,t])-\mu_a^-((s,t])\qquad(0\le s\le t\le1)$$
(`coordinate_measures`). Continuity also makes them atomless.

*Sums as measures.* Expanding each increment as a difference of two measures of a cell
$I_j=(\frac{j}{n+1},\frac{j+1}{n+1}]$ and multiplying out,
$$\Sigma^w_n(\gamma)=\sum_{\epsilon\in\{\pm\}^k}\Bigl(\prod_i\epsilon_i\Bigr)
\Bigl(\bigotimes_i\mu^{\epsilon_i}_{w_i}\Bigr)\Bigl(\bigcup_{j_0<\cdots<j_{k-1}}I_{j_0}\times\cdots\times I_{j_{k-1}}\Bigr).$$
The union of ordered boxes converges pointwise to the open simplex $\{u_1<\cdots<u_k\}$ in
$(0,1]^k$: a strictly increasing tuple eventually lies in strictly increasing cells, and a tuple
with a repeated or decreasing entry never lies in an ordered box. By dominated convergence each
product-measure term converges to the product measure of the simplex
(`positive_measure_convergence`). So the limit exists and equals the signed product measure of the
simplex, which is the iterated Stieltjes integral. $\square$

The identification with the product measure of the simplex is stated in Lean as
`HamblyLyons.signature_eq_iterated_stieltjes` (in `Supplement.lean`), for any decomposition of the
coordinate Stieltjes measures into finite measures.

## 2. Upper bound (`Root_BLeLengthPow`)

The upper bound gives the upper half of the theorem (Section 8) and the upper bounds of Section 10.

> **Lemma 2.** $b_k(\gamma)\le\operatorname{length}(\gamma)^k$ for every $k$.

For $k=0$ this is $1\le1$. Let $\Delta_j=\gamma(\frac{j+1}{n+1})-\gamma(\frac{j}{n+1})$. By
multilinearity, $(F_1\otimes\cdots\otimes F_k)$ applied to the vector of sums $\Sigma_n(\gamma)$ equals
$\sum_{j_0<\cdots<j_{k-1}}F_1(\Delta_{j_0})\cdots F_k(\Delta_{j_{k-1}})$ (`pure_evaluation`,
`signatureSum_evaluation`), whose norm is at most
$\sum_{j_0<\cdots<j_{k-1}}\prod_i|\Delta_{j_i}|\le\frac1{k!}\bigl(\sum_j|\Delta_j|\bigr)^k$: the $k!$
permutations of a strictly increasing tuple are distinct tuples in the full expansion of the power
(`ordered_simplex_bound`). Since $\sum_j|\Delta_j|\le\operatorname{length}(\gamma)$
(`partition_length_le`), each evaluation of the $n$-th sum is at most
$\operatorname{length}(\gamma)^k/k!$; the bound passes to the limit coordinatewise
(`signature_evaluation_bound`) and then to the supremum. $\square$

In particular $B(\alpha)$ converges for all $\alpha\ge0$, $1\le B(\alpha)\le e^{\alpha L'}$ where
$L'=\operatorname{length}(\gamma)$, and $C_\alpha>0$.

## 3. Scalar comparison (`Root_CLeB`)

The comparison transfers lower bounds on $c_k$ (Section 5) to $b_k$.

> **Lemma 3.** $c_k(\gamma)\le b_k(\gamma)$.

Given covectors with $0<\|\ell_i\|\le1$, set $F_i(v)=\frac{\ell_i(v)}{\|\ell_i\|}\,\mathrm{Id}_{d+1}$, so
$\|F_i\|=1$ and $(F_1\otimes\cdots\otimes F_k)(x)=\frac{\langle x,\ell_1\otimes\cdots\otimes\ell_k\rangle}{\prod\|\ell_i\|}\mathrm{Id}$,
whose operator norm is at least $|\langle x,\ell_1\otimes\cdots\otimes\ell_k\rangle|$
(`scalar_embedding`, `scalar_rescale`). If some $\ell_i=0$ the evaluation is 0 and nonnegativity
suffices (`scalar_zero`); this covers $d=0$, where the supremum defining $\|\cdot\|_{\to A}$ is over
the empty set and equals 0 by convention. The supremum defining $\|x\|_{\to A}$ is bounded above
by $\sum_w|x^w|$, so the comparison of suprema is legitimate. $\square$

## 4. Shuffle identity and supermultiplicativity

Supermultiplicativity turns the limsup of Section 5 into the lower bound of Section 8 and into the
limits of Section 10.

> **Lemma 4** (`Root_CSupermultiplicative_CoordinateShuffle`). For words $w$ of length $p$ and $v$
> of length $q$,
> $$S_p(\gamma)^w\,S_q(\gamma)^v=\sum_{\substack{s\subseteq\{1,\dots,p+q\}\\|s|=p}}S_{p+q}(\gamma)^{w\sqcup_s v},$$
> where $w\sqcup_s v$ places the letters of $w$ in order at the positions of $s$ and those of $v$ in
> order at the complementary positions.

At the level of sums: the product $\Sigma^w_n\Sigma^v_n$ is a sum over pairs of increasing cell
tuples. Pairs using disjoint cells correspond bijectively, by sorting the union, to pairs (shuffle
$s$, increasing $(p+q)$-tuple) (`exists_shuffle`, `split`, `disjoint_shuffle`), and contribute exactly
$\sum_s\Sigma^{w\sqcup_sv}_n$. Pairs sharing a cell contribute at most a constant (depending on $p,q$) times
$\max_j|\Delta_j|\cdot V^{p+q-1}$ with $V=\operatorname{length}(\gamma)$ (a union bound over the
colliding positions, `collision_bound`). By uniform continuity on $[0,1]$,
$\max_j|\Delta_j|\to0$ (`increments_small`), so the error vanishes and Lemma 1 gives the
identity in the limit. $\square$

> **Lemma 5** (`Root_CSupermultiplicative`). $c_p\,c_q\le c_{p+q}$ for all $p,q$.

By multilinearity Lemma 4 extends to arbitrary covectors:
$\langle S_p,\ell\rangle\langle S_q,\ell'\rangle=\sum_s\langle S_{p+q},\ell\sqcup_s\ell'\rangle$
(`scalar_shuffle`). Each of the $\binom{p+q}{p}$ terms is at most $\|S_{p+q}\|_\varepsilon$ in
absolute value, so $\|S_p\|_\varepsilon\|S_q\|_\varepsilon\le\binom{p+q}p\|S_{p+q}\|_\varepsilon$
(`norm_shuffle_bound`), and multiplying by $p!\,q!$ gives the claim (`factorial_normalization`). The
cases $p=0$ or $q=0$ are trivial since $c_0=1$. This is Chang–Lyons–Ni's super-multiplicativity
[CLN, Theorem 1] for the injective norm. $\square$

## 5. Sharp growth of the scalar sequence (`Root_ScalarGrowth`)

This section proves the sharp-growth input, by contradiction. The argument uses two tools: a moment
support lemma (§5.1), and a pair of measures whose moments are controlled by $c$ but which a test
function separates (§5.2, proved in Sections 6 and 7).

> **Proposition 6.** If $\eta$ is a shortest representative of $\gamma$, then
> $\limsup_{k\to\infty}c_k(\gamma)^{1/k}=L$.

Since $c(\gamma)$ depends only on the signature, $c(\gamma)=c(\eta)$, and $\eta$ is a shortest
representative of itself. By Lemmas 2 and 3, $c_k\le L^k$, so the limsup is at most $L$.

Suppose it is $<L$ and choose $r$ with $\limsup_kc_k^{1/k}<r<L$, $r>0$. Then there is $C\ge0$ with
$c_k\le Cr^k$ for all $k$ (`coefficient_bound`). Proposition 8 below (applied to $\eta$ and $r$)
yields $q\in\mathbb N$, $A\ge0$, finite positive measures $\mu,\nu$ on $[-L,L]$ and a continuous,
compactly supported $f$ vanishing on $(-\infty,r]$ with $\int f\,d\mu\ne\int f\,d\nu$ and
$$\Bigl|\int x^k\,d\mu-\int x^k\,d\nu\Bigr|\le A\,c_{k+q}\le (ACr^q)\,r^k\qquad(k\ge0).$$
Lemma 7 then forces $\int f\,d\mu=\int f\,d\nu$, a contradiction. $\square$

### 5.1 Moment support lemma (`Root_ScalarGrowth_MomentSupport`)

> **Lemma 7.** Let $\mu,\nu$ be finite positive measures on $\mathbb R$ vanishing outside $[-B,B]$,
> and $r>0$, $C\ge0$ with $|m_k|\le Cr^k$ for all $k$, where $m_k=\int x^k\,d\mu-\int x^k\,d\nu$.
> Then $\int f\,d\mu=\int f\,d\nu$ for every continuous compactly supported $f$ vanishing on
> $(-\infty,r]$.

Let $\rho=\mu-\nu$. The series $H(z)=\sum_{k\ge0}m_kz^{-k-1}$ is holomorphic on the half-plane
$\{\operatorname{Re}z>r\}$ (there $|z|\ge\operatorname{Re}z$, so the series converges locally
uniformly) and real on the real axis there (`series_differentiable`, `series_real`). For $|z|>B$, expanding the geometric
series under the integral gives $H(z)=G(z):=\int\frac{d\rho(y)}{z-y}$ (`transform_series`). $G$ is
holomorphic on the upper half-plane (`transform_analytic`). Both $H$ and $G$ are therefore
holomorphic on the connected region $\{\operatorname{Re}z>r,\ \operatorname{Im}z>0\}$ and agree on
its nonempty open subset where $|z|>B$, so by the identity theorem $H=G$ on the whole region
(`moment_extension`). For $x>r$ and $y>0$ the point $x+iy$ lies in this region, and as $y\downarrow0$,
$-\frac1\pi\operatorname{Im}G(x+iy)=\int P_y(x-t)\,d\rho(t)$ with the Poisson kernel
$P_y(s)=\frac{y}{\pi(s^2+y^2)}$ (`transform_im`). For a test function $f$ as in the statement,
Fubini and the rescaling $s=yu$ turn $\int f(x)\int P_y(x-t)\,d\rho(t)\,dx$ into an integral against a
fixed integrable kernel, and dominated convergence gives the limit $\int f\,d\rho$
(`weak_inversion`).

*Separated support* (`vanish_separated`). Suppose first that the closed support of $f$ lies in
$(r,\infty)$. Then $K=\{x+iy : x\in\operatorname{supp}f,\ 0\le y\le1\}$ is a compact subset of the
region where $H$ is holomorphic, so $|H|\le M$ on $K$; for each $x\in\operatorname{supp}f$,
$\operatorname{Im}G(x+iy)=\operatorname{Im}H(x+iy)\to\operatorname{Im}H(x)=0$ as $y\downarrow0$.
Dominated convergence (dominating function $M|f|$) gives
$\int f(x)\operatorname{Im}G(x+iy)\,dx\to0$, and with the previous paragraph $\int f\,d\rho=0$.

*General case.* $f$ is only assumed to vanish on $(-\infty,r]$, so its support may contain $r$
(for $f(x)=(x-r)_+(r+1-x)_+$ it is $[r,r+1]$, and for $\rho=\delta_r$ the boundary values
$\operatorname{Im}G(r+iy)=-1/y$ are unbounded near $r$). For $\epsilon>0$ the shifted function
$f_\epsilon(x)=f(x-\epsilon)$ has support in $[r+\epsilon,\infty)\subset(r,\infty)$, so
$\int f_\epsilon\,d\rho=0$ by the separated case. As $\epsilon\downarrow0$, $f_\epsilon\to f$
pointwise and $|f_\epsilon|\le\sup|f|$; since $\mu$ and $\nu$ are finite, dominated convergence gives
$\int f_\epsilon\,d\mu\to\int f\,d\mu$ and $\int f_\epsilon\,d\nu\to\int f\,d\nu$. Hence
$\int f\,d\rho=0$. $\square$

### 5.2 Localized moments (`Root_ScalarGrowth_LocalizedMoments`)

> **Proposition 8.** Let $\eta$ be a shortest representative of itself and $0\le r<L$. There are
> $q$, $A\ge0$, finite positive measures $\mu,\nu$ on $\mathbb R$ vanishing outside $[-L,L]$, and a
> continuous compactly supported $f$ vanishing on $(-\infty,r]$, with
> $\int f\,d\mu\ne\int f\,d\nu$ and $|\int x^k\,d\mu-\int x^k\,d\nu|\le A\,c_{k+q}(\eta)$ for all $k$.

The measures are built from the following objects (file `Localization.lean`). Let
$\mu^\pm_a$ be the coordinate measures of Section 1 for $\eta$, restricted to $(0,1]$ and viewed on
$T$ (`coordinateMeasure`). For $m\ge0$, a word $w\in\{1..d\}^m$ of *marker coordinates* and signs
$\epsilon\in\{\pm\}^m$, the *simplex measure* is the product
$\bigotimes_i\mu^{\epsilon_i}_{w_i}$ restricted to $\{t\in T^m: t_1<\cdots<t_m\}$ (`simplexMeasure`).
With $t_0=0$, $t_{m+1}=1$ (`partition`) and covectors $\ell_0,\dots,\ell_m$ of norm $\le1$, the
*phase* is
$$\Phi(t)=\sum_{i=0}^m\ell_i\bigl(\eta(t_{i+1})-\eta(t_i)\bigr)\qquad(\texttt{phase}).$$
For $s\in T$ and a word $v$, the *prefix coordinate* $p_v(s)$ is the signature coordinate of $\eta$
restricted to $[0,s]$ (`prefixCoordinate`, defined by rescaled ordered sums). A *prefix monomial*
$P$ is a finite list of pairs (marker index $i$, word $v$), with weight
$W_P(t)=\prod_{(i,v)\in P}p_v(t_i)$ (`weight`); let $Q_P$ be the total length of its words. Finally,
with $s_\epsilon=\prod_i\epsilon_i$ and $x_\pm=\max(\pm x,0)$,
$$\mu_\pm=\sum_\epsilon\Phi_*\Bigl((s_\epsilon W_P)_\pm\cdot\Bigl(\bigotimes_i\mu^{\epsilon_i}_{w_i}\Bigr)_{\rm simplex}\Bigr)
\qquad(\texttt{partMeasure}),$$
the sum over $\epsilon$ of the pushforwards of the positive (for $\mu_+$) or negative (for $\mu_-$)
part of each signed term. These are in general not the Jordan parts of the signed measure
$\sum_\epsilon s_\epsilon W_P\,(\bigotimes_i\mu^{\epsilon_i}_{w_i})_{\rm simplex}$; only the difference
$\mu_+-\mu_-$, which is its pushforward under $\Phi$, is used.

By construction $|\Phi|\le L$ on ordered tuples (the phase is at most a polygonal sum,
`polygonal_bound`, `phase_bound`), so $\mu_\pm$ vanish outside $[-L,L]$; they are finite when $W_P$ is
continuous (`part_finite`). For every continuous $g$,
$$\int g\,d\mu_+-\int g\,d\mu_-=\sum_\epsilon\int\Bigl(\prod_i\epsilon_i\Bigr)W_P(t)\,g(\Phi(t))\,
d\Bigl(\bigotimes_i\mu^{\epsilon_i}_{w_i}\Bigr)_{\rm simplex}(t)\qquad(\ast)$$
(`moment_eq`, `pairing_eq`).

Proposition 8 follows from two independent statements: Proposition 9 supplies $m,\ell,w,P,f$ with
$W_P$ continuous and $\int f\,d\mu_+\ne\int f\,d\mu_-$; Proposition 13 bounds the moments by
$c_{k+m+Q_P}$. Take $q=m+Q_P$, $A=1$. $\square$

## 6. Detection by one prefix monomial (`…_PrefixLocalization`)

This section proves the detection half of the construction in §5.2: some prefix monomial makes
$\mu_+$ and $\mu_-$ differ above $r$.

> **Proposition 9.** Let $\eta$ be a shortest representative of itself and $0\le r<L$. There exist
> $m$, covectors $\ell_0..\ell_m$ of norm $\le1$, a marker word $w$, a prefix monomial $P$ with
> $W_P$ continuous on $T^m$, and a continuous compactly supported $f$ vanishing on $(-\infty,r]$, such
> that $\int f\,d\mu_+\ne\int f\,d\mu_-$.

Proposition 9 combines three facts.

**(a) Prefix embedding** (`…_PrefixEmbedding`, Lemma 10): each $s\mapsto p_v(s)$ is continuous, and
if $p_v(s)=p_v(t)$ for all words $v$ then $\eta$ is constant on the interval between $s$ and $t$.

**(b) A time-weight witness** (`…_StieltjesWitness`, Lemma 11): there are $m,\ell,w,f$ as above and
a continuous $g:T^m\to\mathbb R$ that is *flat-invariant* (i.e. $g(s)=g(t)$ whenever, for every
$i$, $\eta$ is constant between $s_i$ and $t_i$), with
$$\sum_\epsilon\Bigl(\prod_i\epsilon_i\Bigr)\int g(t)\,f(\Phi(t))\,d\Bigl(\bigotimes_i\mu^{\epsilon_i}_{w_i}\Bigr)_{\rm simplex}(t)\ne0 .$$

**(c) Stone–Weierstrass** (`exists_monomial`): let $X$ be compact, $(p_i)$ a family in $C(X)$,
$g\in C(X)$ constant on the common fibres of the $p_i$, and $\Lambda$ a continuous linear functional
on $C(X)$ with $\Lambda(g)\ne0$. Then $\Lambda(\prod_{i\in l}p_i)\ne0$ for some finite list $l$.
*Proof:* $g$ factors through the compact image $K$ of $x\mapsto(p_i(x))_i$ as a continuous function;
polynomials in the coordinate functions are a unital point-separating subalgebra of $C(K)$, hence
dense; if $\Lambda$ killed every monomial it would kill $g$.

*Proof of Proposition 9.* Take $m,\ell,w,g,f$ from (b). Apply (c) on $X=T^m$ to the family
$p_{(i,v)}(t)=p_v(t_i)$ (continuous by (a)) and the functional
$\Lambda(h)=\sum_\epsilon(\prod\epsilon_i)\int h\,f(\Phi)\,d(\bigotimes_i\mu^{\epsilon_i}_{w_i})_{\rm simplex}$ (`pairingMap`), which is
continuous since the measures are finite. If $p_v(s_i)=p_v(t_i)$ for all $(i,v)$, then by (a) $\eta$
is constant between each $s_i$ and $t_i$, so $g(s)=g(t)$ by flat-invariance. Hence some monomial
$P$ has $\Lambda(W_P)\ne0$, which by $(\ast)$ is $\int f\,d\mu_+\ne\int f\,d\mu_-$. $\square$

### 6.1 Prefix embedding (Lemma 10) and loop erasure (`…_PrefixEmbedding_EraseSignature`)

This subsection proves fact (a). The key step is erasure: cutting out the piece between two times
with equal prefix signatures does not change the signature.

> **Lemma 10a** (erasure). Let $s\le t$ in $T$ with $p_v(s)=p_v(t)$ for every word $v$, and let
> $\zeta$ agree on $[0,1]$ with $\eta$ on $[0,s]\cup(t,1]$ and equal $\eta(s)$ on $(s,t]$. Then
> $\zeta$ has the same signature as $\eta$.

Writing $S^w[a,b]$ for the signature coordinate of $\eta$ on $[a,b]$ (`intervalCoordinate`), the
iterated integral over the simplex in $[0,1]$ splits according to how many variables lie at or
before a cut point (`exists_cut`, `cut_cover`, `signed_split`), giving Chen's identity
$S^w[0,1]=\sum_{j}S^{w_{<j}}[0,s]\,S^{w_{\ge j}}[s,1]$ (`chen_of_mass_split`), and likewise on any
$[a,c]$ cut at $b$. The degree-one prefix coordinates are $p_i(u)=\eta^i(u)-\eta^i(0)$
(`prefix_one`), so $\eta(s)=\eta(t)$; hence $\zeta$ is continuous, and it agrees with $\eta$ on
$[0,s]$ and on $[t,1]$. Chen's identity at $t$ and $S^{v}[0,t]=p_v(t)=p_v(s)=S^{v}[0,s]$ for every
word $v$ (on $[0,t]$ the ordered sums defining `intervalCoordinate` are the sums defining $p_v(t)$,
so the two limits agree) give $S^w(\eta)=\sum_jS^{w_{<j}}[0,s]\,S^{w_{\ge j}}[t,1]$. For $\zeta$, which is constant on
$[s,t]$ and so has trivial signature there (`interval_constant`), Chen's identity on $[0,t]$ cut at
$s$ leaves only the term with empty tail, so $S_\zeta^{v}[0,t]=S_\zeta^{v}[0,s]=S^{v}[0,s]$; Chen's
identity at $t$ then gives the same right-hand side for $\zeta$ (`erase_of_chen`). $\square$

> **Lemma 10** (`…_PrefixEmbedding`). Each $p_v$ is continuous on $T$; and if $\eta$ is a shortest
> representative of itself and $p_v(s)=p_v(t)$ for all $v$, then $\eta$ is constant between $s$
> and $t$.

*Continuity.* $p_v(s)$ is the signed product mass of the simplex in $(0,s]^k$ for atomless
measures (`prefix_formula`), which is continuous in $s$ (`simplex_mass_continuous`). The Lean
statement carries the shortest-representative hypothesis here too; this argument does not use it.
*Constancy.* Take $s\le t$. The degree-one prefix coordinates give $\eta(s)=\eta(t)$ (`endpoints_eq`), so the path
$\zeta$ of Lemma 10a is a continuous BV path of length
$\operatorname{length}(\eta)-\operatorname{Var}(\eta;[s,t])$ (`erase_segment`). By Lemma 10a it has
the same signature, so minimality forces $\operatorname{Var}(\eta;[s,t])=0$. $\square$

### 6.2 The time-weight witness (Lemma 11, `…_StieltjesWitness`)

This subsection proves fact (b). It first chooses a polygon with the least number of markers, then
applies a tensor-detection lemma.

Since $r<L=\sup$ of polygonal sums, there are points $0\le u_0\le\cdots\le u_n\le1$ with
$\sum|\eta(u_{i+1})-\eta(u_i)|>r$; adjoining the endpoints $0,1$ as $t_0,t_{m+1}$ and choosing
norming covectors $\ell_i$ ($\|\ell_i\|\le1$, $\ell_i(\Delta_i)=|\Delta_i|$) gives a monotone marker
tuple with $\Phi>r$ (`exists_polygon`). Among all $m$ admitting a monotone tuple and covectors with
$\Phi>r$, take the least (`minimal_polygon`). Then the tuple $t^*$ is strictly monotone including
the endpoints, and every monotone but not strictly monotone tuple $s$ satisfies $\Phi(s)\le r$:
otherwise a repeated vertex could be deleted together with its zero-length gap and that gap's
covector without changing $\Phi$ (`delete_marker`), contradicting minimality.

Choose a continuous compactly supported $f$ with $f=1$ at $\Phi(t^*)$ and $f=0$ on $(-\infty,r]$, and
put $H(t)=f(\Phi(t))$. Then $H$ is flat-invariant (moving a marker through a subpath on which $\eta$
is constant does not change $\Phi$, `phase_flat`), vanishes on the boundary of the ordered simplex
(the previous paragraph), and $H(t^*)\ne0$. Lemma 12 now supplies $w$ and $g$. $\square$

> **Lemma 12** (`…_TensorDetection`). Let $H\in C(T^m)$ be flat-invariant, vanish at every monotone
> tuple that is not strictly monotone (endpoints included), and be nonzero at some strictly monotone
> tuple. Then for some word $w$ and some flat-invariant $g\in C(T^m)$,
> $\sum_\epsilon(\prod_i\epsilon_i)\int gH\,d(\bigotimes_i\mu^{\epsilon_i}_{w_i})_{\rm simplex}\ne0$.

Extend $H$ by zero off the closed ordered simplex $\{t : 0\le t_1\le\cdots\le t_m\le1\}$ to a function
$F$ on the whole cube $T^m$; the boundary vanishing makes $F$ continuous. $F$ is still flat-invariant: if $\eta$ is constant
between $s_i$ and $t_i$ for every $i$, then for every $u$ in the box
$K=\prod_i[\min(s_i,t_i),\max(s_i,t_i)]$ the path $\eta$ is also constant between $s_i$ and $u_i$, so
$H(u)=H(s)$ by flat-invariance of $H$; hence $F$ takes values in $\{0,H(s)\}$ on the connected set
$K$, and being continuous it is constant there, so $F(s)=F(t)$. Finally, $F$ equals $H\cdot\mathbf 1_{\{t_1<\cdots<t_m\}}$ off a set on which $H$ vanishes, and $F(t)=0$
whenever some $t_i\in\{0,1\}$ (`extension_continuous`, `extension_flat`, `extension_boundary`,
`extension_eq_indicator`). $F$ is not identically zero. Suppose the pairing vanished for every $w$
and every flat-invariant $g$; in particular for every product $g(t)=\prod_ig_i(t_i)$ of
flat-invariant one-variable functions. The integral over the cube of a product measure factors
variable by variable (`integral_cons`, `pair_cons`). Induction on $m$ (`cube_zero`): for a
coordinate $a$ and a flat-invariant $g_0\in C(T)$, the partial integral
$$G(t_2,\dots,t_m)=\int g_0(x)F(x,t_2,\dots,t_m)\,d\mu_a^+(x)-\int g_0(x)F(x,t_2,\dots,t_m)\,d\mu_a^-(x)$$
is continuous, flat-invariant, and vanishes whenever some $t_i\in\{0,1\}$ (because $F$ does), and
its pairings with products of $m-1$ tests are pairings of $F$ with products of $m$ tests, hence 0;
by induction $G\equiv0$. So for fixed $(t_2,\dots,t_m)$ the one-variable function
$x\mapsto F(x,t_2,\dots,t_m)$ is flat-invariant, vanishes at $x=0$ and $x=1$, and has vanishing
pairing with every $a$ and every flat-invariant $g_0$; Lemma 12a makes it zero. Hence $F\equiv0$
(`detection_of_scalar_separation`), a contradiction. $\square$

> **Lemma 12a** (`…_ScalarSeparation`). Let $F\in C(T)$ be flat-invariant with $F(0)=F(1)=0$, and
> suppose $\int gF\,d\mu_a^+-\int gF\,d\mu_a^-=0$ for every coordinate $a$ and every flat-invariant
> $g\in C(T)$. Then $F\equiv0$.

Let $\tau(s)=\operatorname{Var}(\eta;[0,s])$, a continuous nondecreasing *clock* with
$\tau(s)=\tau(t)$ exactly when $\eta$ is constant between $s$ and $t$ (`exists_clock`). For every
continuous $\varphi$, the test function $g=F\cdot(\varphi\circ\tau)$ is flat-invariant (because $F$
is), so the hypothesis says that the pushforwards under $\tau$ of $F^2\mu_a^+$ and $F^2\mu_a^-$
agree. If $s\le t$ and $\tau(s)=\tau(t)$, then $\eta^a$ is constant on $[s,t]$, so $\mu_a^+$ and
$\mu_a^-$ agree on every subinterval of $(s,t]$ and the two weighted measures give $(s,t]$ equal
mass. Two finite measures on $T$ with the same pushforward under a continuous monotone $q$ that give
equal mass to every interval $(s,t]$ with $s\le t$ and $q(s)=q(t)$ are equal
(`map_injective_of_flat_intervals`: the mass of $[0,t]$ is the mass of $q^{-1}((-\infty,q(t)])=[0,b]$
minus the mass of $(t,b]$, where $b$ is the largest time with $q(b)=q(t)$). Hence $F^2\mu_a^+=F^2\mu_a^-$ for every $a$
(`weighted_measures_eq`). On an interval $[s,t]$ where $F$ has no zero the density $F^2$ can be
cancelled (`restrict_eq_of_weighted_eq`), so $\eta^a(t)-\eta^a(s)=\mu_a^+((s,t])-\mu_a^-((s,t])=0$
at every intermediate time and every $a$: $\eta$ is constant on $[s,t]$ (`flat_on_nonzero`), and
flat-invariance gives $F(s)=F(t)$. So $F$ is locally constant on $\{F\ne0\}$; if $F(x)\ne0$, the
level set $\{F=F(x)\}$ is then open and closed in the connected space $T$, hence all of $T$,
contradicting $F(0)=0$ (`zero_of_constant_nonzero_intervals`). $\square$

## 7. The marked moment bound (`…_MarkedMomentBound`)

This section proves the moment-bound half of the construction in §5.2: the moments of
$\mu_+-\mu_-$ are bounded by $c$.

> **Proposition 13.** For every path $\gamma$, covectors $\ell_0..\ell_m$ of norm $\le1$, marker
> word $w$, prefix monomial $P$ with $W_P$ continuous, and $k\ge0$,
> $$\Bigl|\int x^k\,d\mu_+-\int x^k\,d\mu_-\Bigr|\le c_{k+m+Q_P}(\gamma).$$

Introduce $N=k+m+Q_P$ labelled *letters*: $k$ phase letters, $m$ marker letters, and one letter for
each position of each prefix word (`Letters`). A *placement* is a bijection from letters to
$\{0,\dots,N-1\}$ (their order in time); there are exactly $N!$ placements. It is *admissible* if
the markers appear in order and each prefix word appears in order and before its marker
(`Admissible`). Reading the letters in time order gives a word of covectors: a phase letter uses the
covector $\ell_i$ of the gap between markers it falls in, a marker letter uses the coordinate
projection $e^*_{w_i}$, and a prefix letter the projection of its coordinate (`covectors`).

> **Lemma 14** (marked shuffle identity, `…_ShuffleIdentity`).
> $$\sum_\epsilon\int\Bigl(\prod_i\epsilon_i\Bigr)W_P(t)\,\Phi(t)^k\,d\Bigl(\bigotimes_i\mu^{\epsilon_i}_{w_i}\Bigr)_{\rm simplex}
> =\sum_{e\ \text{admissible}}\bigl\langle S_N(\gamma),\ \text{covectors}(e)\bigr\rangle .$$

Given Lemma 14, Proposition 13 follows from $(\ast)$ with $g(x)=x^k$: each admissible term is at
most $\|S_N\|_\varepsilon$ because all covectors have norm $\le1$, and there are at most $N!$
placements, so the total is at most $N!\,\|S_N\|_\varepsilon=c_N$ (`expansion_bound`). Note that the
phase letters are labelled, so no $1/k!$ appears; the factor $k!$ in $c$ is exactly cancelled.

*Proof of Lemma 14.* Both sides are limits of the same finite sums on the uniform grid.

1. *Right side* (`distinct_sum`, `marked_error_tendsto`): the labelled sum
   $\sum_{x}\mathbf 1[x\text{ respects the order constraints}]\prod_{a}\text{cov}_a(\Delta_{x(a)})$ over
   assignments $x$ of letters to cells (`labeledSum`, file `MarkedRiemannSums.lean`), restricted to
   injective assignments, equals by sorting (`unsort`, `sort_sum`) the admissible-placement sum of
   ordered sums $\Sigma_n$, which converges to the right side by Lemma 1. Non-injective assignments
   contribute at most a constant times $\max_j|\Delta_j|$
   (`collisions_bound`, `marked_error_bound`), which tends to 0 by continuity.
2. *Left side* (`…_Quadrature`, Lemma 15): the same labelled sum converges to the left side.

> **Lemma 15** (`…_Quadrature`). The labelled sums converge to
> $\sum_\epsilon\int(\prod\epsilon_i)W_P\,\Phi^k\,d(\bigotimes_i\mu^{\epsilon_i}_{w_i})_{\rm simplex}$.

The labelled sum factors: prefix words are independent of each other and of the phase letters
(`prefix_factorization`), and summing the $k$ independent phase letters, each over all cells in
every gap with the gap's covector, gives the $k$-th power of a discrete phase
(`labeled_factorization`, `phase_expansion`). Summation by parts identifies the discrete phase
with $\Phi$ evaluated at the right endpoints of the marker cells (`telescope_*`, `gridPhase_eq`). So
the labelled sum equals a *marker sum* $\sum_{j\text{ increasing}}\text{(prefix sums truncated at the
marker cells)}\cdot F(\text{grid times})\cdot\prod_i(\Delta_{j_i})^{w_i}$ with the continuous test
function $F=\Phi^k$ (`labeled_eq_markerSum`, file `PrefixQuadrature.lean`), and Lemma 16 applies.
$\square$

> **Lemma 16** (`…_MarkerQuadrature`). For every continuous $F:T^m\to\mathbb R$ and prefix monomial
> $P$ with $W_P$ continuous, the marker sums converge to
> $\sum_\epsilon\int(\prod\epsilon_i)W_P\,F\,d(\bigotimes_i\mu^{\epsilon_i}_{w_i})_{\rm simplex}$.

Each truncated prefix sum, with a cutoff moving with the grid, converges to $p_v$ at the limiting
time: it is the signed product mass of a union of ordered boxes below the cutoff, and away from the
limiting boundary box membership eventually agrees with membership in the limiting simplex; the
boundary is null since the measures are atomless (`eventually_prefixBox`, `prefix_tendsto`). The
marker sum is then the integral, against the positive product measures, of a step function that is
uniformly bounded (`prefix_bound`) and converges pointwise on ordered tuples; bounded convergence
gives the claim (`positive_quadrature`, `quadrature_of_prefix`). $\square$

## 8. The lower bound and the assembly

This section proves the Tauberian input and assembles the theorem.

> **Lemma 17** (`Root_ExponentialAverageLowerBound`). Let $u,v:\mathbb N\to\mathbb R$ with
> $u_0=v_0=1$, $0\le v_k\le u_k\le L^k$, $v_pv_q\le v_{p+q}$, $L>0$ and
> $\limsup_kv_k^{1/k}=L$. Then for every $r<L$, eventually
> $\log\bigl(\sum_k\frac{\alpha^k}{k!}u_k\bigr)/\alpha>r$.

Pick $n\ge1$ with $\lambda:=v_n^{1/n}>\max(r,0)$. Supermultiplicativity gives
$v_{jn}\ge v_n^j=\lambda^{jn}$, hence $u_{jn}\ge\lambda^{jn}$. Group the exponential series of
$x=\alpha\lambda\ge1$ into blocks of $n$ consecutive terms: every term $x^{jn+i}/(jn+i)!$ with
$0\le i<n$ is at most $x^n\cdot x^{jn}/(jn)!$, so
$$e^{\alpha\lambda}\le n\,(\alpha\lambda)^n\sum_j\frac{(\alpha\lambda)^{jn}}{(jn)!}
\le n\,(\alpha\lambda)^n\,B_u(\alpha)$$
(`exp_le_polynomial_average`). Taking logarithms,
$\log B_u(\alpha)/\alpha\ge\lambda-\bigl(\log n+n\log\lambda+n\log\alpha\bigr)/\alpha\to\lambda>r$. $\square$

*Proof of the Theorem* (`Root`). Let $u=b(\gamma)$, $v=c(\gamma)$. Since $b$ depends only on the
signature, Lemma 2 applied to $\eta$ gives $u_k\le L^k$; Lemma 3 gives $v\le u$; Lemma 5 gives
supermultiplicativity; Proposition 6 gives $\limsup v_k^{1/k}=L$. If $L=0$ then $u_k=0$ for
$k\ge1$, $B(\alpha)=1$, and $\log B(\alpha)/\alpha=0$. If $L>0$, Lemma 17 gives the lower bound
and $B(\alpha)\le e^{\alpha L}$ the upper bound, so $\log B(\alpha)/\alpha\to L$
(`exponentialAverage_growth`). Finally $B(\alpha)\ge1>0$, so
$1+\log C_\alpha/\alpha=\log B(\alpha)/\alpha$ for $\alpha>0$ (`poisson_log_identity`). $\blacksquare$

## 9. Remarks on alternative routes and on the $k$-th-root form

* **Arclength parametrization.** One could reparametrize the shortest representative by arc length,
  making the prefix-signature map injective. The proof above works on $[0,1]$ throughout: Lemma 10
  gives "equal prefix signatures imply the path is constant in between", and flat-invariance is
  carried through Lemmas 11–12a, where the cumulative-variation clock plays the role of arc length.
* **Support lemma.** One could state the support lemma for Laplace transforms
  ($|\int e^{\alpha x}d\rho|\le Ke^{r\alpha}$) and reach it through the exponential series. Here the
  moments of the phase pushforward are bounded directly (Proposition 13) and the moment form,
  Lemma 7, is used.
* **Localization.** One could localize with product test functions near a chosen polygon. Here the
  polygon has the least number of markers, so that the test function vanishes on the simplex
  boundary, and it is detected by the tensor-product separation argument of Lemmas 11, 12 and 12a.
* **Counting.** One could count the interleavings of prefix letters with the $k$ phase letters and
  sum over the distribution of the phase letters among the gaps. Here the phase letters are
  labelled and all $N!$ placements are bounded at once (Proposition 13), which gives the bound
  $c_N$ directly.
* **Tauberian step.** One could use Stirling's formula for $k!$ at $k\approx a\alpha$. Here the
  block estimate of Lemma 17 is used.

*The $k$-th-root form.* Lemma 5 alone does not make $c_k^{1/k}$ converge (the sequence
$1,0,1,0,\dots$ is supermultiplicative); Section 10 proves the limit under eventual positivity of
$c_k$. When $L=0$ all levels $k\ge1$ vanish and $b_k^{1/k}\to0$
(`HamblyLyons.root_length_of_length_zero`). For $L>0$ the hypothesis is not proved here. As an
unformalized remark: the signature of $\gamma$ is then not trivial, since a constant path would
otherwise be a representative of length 0, so $\gamma$ is not tree-like [HL, Theorem 4], and the
non-vanishing theorem of Boedihardjo–Geng [BG, Theorem 2] would give eventual positivity. Eventual positivity cannot be dropped from
the argument: the corrigendum [CLN'] restricts the proofs of [CLN] to the indices $k$ with
$S_k\ne0$ and restores the unrestricted claim only by citing [BG]. The non-vanishing theorem is not
part of the formalization.

## 10. The $k$-th-root form (`LimsupB`, `KthRootC`, `KthRootB`)

This section proves the three $k$-th-root theorems from the inputs of Sections 2–5.

> **Lemma 18** (`LimsupB`, `HamblyLyons.limsup_root_length`). If $\eta$ is a shortest
> representative of $\gamma$, then $\limsup_kb_k^{1/k}=L$.

*Proof.* Since $b$ depends only on the signature, Lemma 2 applied to $\eta$ gives
$0\le b_k(\gamma)=b_k(\eta)\le L^k$, so $b_k^{1/k}\le L$ for $k\ge1$ and the roots are bounded;
hence $\limsup_kb_k^{1/k}\le L$. Lemma 3 gives $0\le c_k\le b_k$, so $c_k^{1/k}\le b_k^{1/k}$ for
every $k$, and by Proposition 6, $L=\limsup_kc_k^{1/k}\le\limsup_kb_k^{1/k}$. $\square$

> **Lemma 19** (`KthRootC`, `HamblyLyons.root_length_injective`). If $\eta$ is a shortest
> representative of $\gamma$ and there is $k_0$ with $c_k>0$ for all $k\ge k_0$, then
> $c_k^{1/k}\to L$.

*Proof.* The roots are bounded by $\operatorname{length}(\gamma)$ (Lemmas 2 and 3), so for every
$a>L=\limsup_kc_k^{1/k}$ (Proposition 6), eventually $c_k^{1/k}<a$. For the lower bound let $a<L$.
Since the limsup exceeds $a$, there is $n\ge\max(k_0,1)$ with $c_n^{1/n}>a$, and $c_n>0$. Fix a
residue $0\le r<n$ and put $m=jn+r+k_0$. Lemma 5, applied $j$ times, gives
$c_m\ge c_n^j\,c_{r+k_0}$ with $c_{r+k_0}>0$, so
$$c_m^{1/m}\ge\exp\Bigl(\frac{j\log c_n+\log c_{r+k_0}}{jn+r+k_0}\Bigr)
\xrightarrow[j\to\infty]{}c_n^{1/n}>a.$$
Hence $c_m^{1/m}>a$ for all large $m$ in each of the $n$ progressions $r+k_0+n\mathbb N$, and so
for all large $m$. $\square$

The progressions are shifted by $k_0$ so that the remainder factor $c_{r+k_0}$ is positive; this is
where the hypothesis is used. This is the argument of Fekete's lemma [F] for supermultiplicative
sequences, with the limsup identity of Proposition 6 in place of the supremum.

> **Lemma 20** (`KthRootB`, `HamblyLyons.root_length`). Under the hypotheses of Lemma 19,
> $b_k^{1/k}\to L$.

*Proof.* For $k\ge\max(k_0,1)$, Lemmas 3 and 2 (at $\eta$) give $0<c_k\le b_k\le L^k$, so
$c_k^{1/k}\le b_k^{1/k}\le L$. Lemma 19 and the squeeze give the limit. $\square$

## References

[HL] B. Hambly and T. Lyons, *Uniqueness for the signature of a path of bounded variation and the
reduced path group*, Annals of Mathematics 171 (2010), 109–167.
https://doi.org/10.4007/annals.2010.171.109

[CLN] J. Chang, T. Lyons and H. Ni, *Super-multiplicativity and a lower bound for the decay of the
signature of a path of finite length*, C. R. Math. Acad. Sci. Paris 356 (2018), 720–724.
https://doi.org/10.1016/j.crma.2018.05.010

[F] M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
ganzzahligen Koeffizienten*, Math. Z. 17 (1923), 228–249.

[CLN'] J. Chang, T. Lyons and H. Ni, Corrigendum to "Super-multiplicativity and a lower bound for
the decay of the signature of a path of finite length", C. R. Math. Acad. Sci. Paris 356 (2018),
no. 10, 987. https://doi.org/10.1016/j.crma.2018.09.009

[BG] H. Boedihardjo and X. Geng, *A non-vanishing property for the signature of a path*, C. R. Math.
Acad. Sci. Paris 357 (2019), no. 2, 120–129. https://doi.org/10.1016/j.crma.2018.12.006
