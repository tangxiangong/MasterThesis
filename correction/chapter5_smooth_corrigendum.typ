// Formal English corrigendum; native, self-contained Typst source.
// Compile: typst compile chapter5_smooth_corrigendum.typ chapter5_smooth_corrigendum.pdf
// No external Typst packages, bibliography files, or LaTeX installation required.
// Keep spaces after scripts before domain/function parentheses.
// Use 'slash' for quotient spaces, and 'dot (...)' for divergence.
// Optional authorship metadata: fill only with the actual corrigendum authors.
#let authors = ()
#let title = [Corrigendum to Chapter 5]
#let subtitle = [Smooth-data analysis of the Crank–Nicolson–SAV finite element scheme]
#set document(title: "Corrigendum to Chapter 5: Smooth-data analysis of the Crank–Nicolson–SAV finite element scheme", author: authors)
#set page(paper: "a4",
  margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1", number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Corrigendum: smooth-data CN–SAV finite element analysis]
      line(length: 100%, stroke: 0.35pt + rgb("#aaaaaa"))
    }
  },
)
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 11pt, lang: "en")
#set par(justify: true, leading: 0.52em, spacing: 0.7em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show math.equation: set block(above: 0.7em, below: 0.7em)
#let statement(name, title: none, body) = figure(
  body, kind: "statement", supplement: name, caption: title,
  numbering: "1", placement: none,
)
#show figure.where(kind: "statement"): it => align(left)[#block(
  breakable: true, above: 0.8em, below: 0.8em,
)[
  #strong[#it.supplement #context counter(figure.where(kind: "statement")).display(it.numbering)#if it.caption != none { [ (#it.caption.body)] }.] #it.body
]]
#let proof(body) = block(breakable: true, above: 0.4em, below: 0.65em)[
  *Proof.* #body #h(1fr) $square$
]
#let unnum(body) = { set math.equation(numbering: none); body }
#let bib-data = ```yaml
Original:
  type: Thesis
  title: "Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation"
  author: ["唐现功"]
  note: "Thesis manuscript, Chapter 5, source file thesis.tex. The title-page metadata records a defence date of 25 May 2023."
HS2007:
  type: Article
  title: "Stability and convergence of the Crank–Nicolson/Adams–Bashforth scheme for the time-dependent Navier–Stokes equations"
  author: ["He, Yinnian", "Sun, Weiwei"]
  date: 2007
  page-range: 837-869
  serial-number:
    doi: "10.1137/050639910"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 45
    issue: 2
LMW2021:
  type: Article
  title: "Second-Order Convergence of the Linearly Extrapolated Crank–Nicolson Method for the Navier–Stokes Equations with H¹ Initial Data"
  author: ["Li, Buyang", "Ma, Shu", "Wang, Na"]
  date: 2021
  page-range: 70
  serial-number:
    doi: "10.1007/s10915-021-01588-8"
  note: "Article 70."
  parent:
    title: "Journal of Scientific Computing"
    volume: 88
    issue: 3
```

#align(center)[
  #text(size: 19pt, weight: "bold")[#title]
  #v(0.35em)
  #text(size: 14pt)[#subtitle]
  #if authors.len() > 0 { v(0.7em); authors.join(", ") }
]
#v(0.65em)
#block[
  #set text(size: 10pt)
  *Abstract.* This corrigendum corrects the stability and error analysis in Chapter 5 of the thesis _Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation_. The original time-stepping scheme retains its unconditional joint velocity–scalar energy stability. The consistency equations, however, contain two sign errors and omit the defect between an averaged exponential auxiliary variable and its midpoint value. The nonlinear convergence argument also uses an unjustified mesh-independent estimate in the velocity $L^2$ norm. We give corrected identities and a complete replacement of the temporal error proof. For smooth initial data, explicit uniform semidiscrete estimates and a graded mesh with exponent $alpha>1/2$ yield second-order temporal accuracy under the sufficient condition $tau^2<=c_* h$ for exactly divergence-free finite elements. Nodal $H^1 ∩ L^infinity$ stability then follows from the proved error estimate. A separate result covers weakly divergence-free elements with the original skew convection form under a stronger sufficient mesh condition.
]
#v(0.3em)
#text(size: 9.5pt)[*Keywords:* corrigendum; Navier–Stokes equations; scalar auxiliary variable; Crank–Nicolson method; finite elements; smooth initial data.]

= Scope and corrections to the original chapter <sec-corrections>

This note concerns Chapter 5, “The Crank–Nicolson–SAV–FEM scheme for the Navier–Stokes equations with smooth initial data,” of the manuscript @Original. The version is identified by its source file, #raw("thesis.tex"), whose title-page metadata records a defence date of 25 May 2023. Original locations below use section numbers and source labels; all other equation and theorem numbers refer to this corrigendum. The original mixed time-stepping scheme is retained.

The algebraic corrections and the substantive proof replacement are summarized below. Here $u(t)$ denotes the exact finite element semidiscrete velocity, $s(t)=e^(-t/T)$, and $U^n,S^n$ denote the fully discrete variables. All remaining notation is defined in @sec-framework.

#block[
  #set text(size: 9.3pt)
  #set par(leading: 0.35em)
  #table(
    columns: (0.32fr, 0.68fr), align: left + top,
    inset: (x: 5pt, y: 6pt), stroke: none,
    table.hline(stroke: 0.6pt),
    table.header([*Original location*], [*Required correction*]),
    table.hline(stroke: 0.4pt),
    [Before #raw("eq:ns-scheme-a1")\ Abstract schemes],
    [The unknown pair belongs to $V_h times RR$. Define $B_h$ by the trilinear form. For a weakly divergence-free space, the projected convective derivative alone omits the divergence correction already present in the mixed scheme.],
    [§5.1; #raw("eq:ns-s1"), #raw("eq:ns-s2")],
    [Initial energy is $norm(U^0)^2+1$. Velocity dissipation contains gradient norms; scalar energy and dissipation contain squares. The exact identities are @eq-energy-be and @eq-energy-cn.],
    [§5.2; #raw("eq:ns-error2")],
    [With the original residual definitions, use $R_v^n=cal(E)_1^n+cal(E)_2^n-cal(E)_5^n+cal(E)_7^n$ and $R_s^n=cal(E)_3^n+cal(E)_4^n-cal(E)_6^n$. The added term is specified in @eq-missing. Both terms in the split of $cal(E)_4^n$ have denominator $s(m_n)$.],
    [Proof of #raw("lemma:ns-consistency")],
    [Use the integral remainder formulas in @eq-euler-kernel–@eq-extrap-kernel. Correct the negative signs in the backward derivative and midpoint-minus-average remainders, and the second-step scalar superscripts.],
    [After #raw("eq:ns-error2")\ #raw("eq:ns-temp8")],
    [Set $overline(e)^n=(e^n+e^(n-1))/2$. Test the CN error equation with $overline(e)^n$. The velocity residual contains $cal(E)_5^n$ and $cal(E)_7^n$, not the scalar $cal(E)_6^n$.],
    [Nonlinear estimate after\ #raw("eq:ns-temp8")\ #raw("lemma:ns-eun")],
    [Replace the asserted $L^2$ nonlinear estimate and the subsequent separate scalar argument by the joint identity @eq-joint, the startup estimate, and the induction in @sec-error.],
    [Final scalar-error lemma and convergence theorem in §5.3],
    [Replace the asserted bounds by @thm-main under its stated hypotheses. Compare the exact velocity at $t_n$, not at an arbitrary time $t$.],
    table.hline(stroke: 0.6pt),
  )
]

== The substantive gap

The estimate used immediately after #raw("eq:ns-temp8") has the form
$ (cal(F)_1^n,overline(e)^n)
  ≲ (norm(tilde(e)^n)+abs(overline(z)^n)) norm(overline(e)^n). $ <eq-original-gap>
It does not follow from the cited trilinear estimate. Even for a smooth background $x$, the first-order operator $d mapsto (x dot nabla)d$ is not uniformly bounded from $L^2$ to $L^2$. Its weak estimate retains a spatial derivative on the test function. Moreover, the fully extrapolated convection contains a quadratic error term.

The CN dissipation does not supply an estimate of extrapolated gradients from midpoint gradients. Indeed, for the arbitrary sequence $e^n=(-1)^n w$,
$ overline(e)^n=0, quad
  tilde(e)^n=(1+r_n)(-1)^(n-1)w. $ <eq-alternating>
This disproves that sequence-norm implication; it is not a counterexample to convergence of the numerical method. The defects invalidate the original proof of a mesh-independent error bound. The replacement below proves the claimed order under explicit sufficient conditions.

= Framework and corrected convergence theorem <sec-framework>

== Problem, spaces, and discrete inequalities

Let $Omega subset RR^2$ be a bounded domain with the Stokes regularity used below. Consider the unforced Navier–Stokes equations with homogeneous Dirichlet boundary conditions and viscosity normalized to one:
$ cases(
  v_t-Delta v+(v dot nabla)v+nabla p=0,
  nabla dot v=0,
  v=0 " on " partial Omega comma quad v(0)=v^0.
) $ <eq-pde>
Write
$ V={w in H_0^1 (Omega)^2: nabla dot w=0}, quad
  H=overline(V)^(L^2), quad
  v^0 in D(A)=H^2 (Omega)^2 ∩ V, $ <eq-data>
where $A$ is the continuous Stokes operator. The required elliptic regularity is in $H^2 (Omega)^2 times (H^1 (Omega) slash RR)$. The additional $L^infinity$ assumption in the original smooth-data statement is redundant in this two-dimensional setting.

The main result concerns conforming, exactly divergence-free spaces $V_h subset V$ on shape-regular, quasi-uniform meshes, with $0<h<=h_0<=1$. Let $P_h$ be the $L^2$ orthogonal projection onto $V_h$. Use $norm(w)=norm(w)_(L^2)$ and $norm(w)_1=norm(nabla w)$. Define
$ (A_h w_h,phi_h)&=(nabla w_h,nabla phi_h), \
  (B_h (a_h,b_h),phi_h)&=b(a_h,b_h,phi_h), \
  b(a,b,w)&=((a dot nabla)b,w), quad a,b,w in V. $ <eq-operators>
Thus $b(a,b,w)=-b(a,w,b)$. Discrete vectors are also regarded as functionals on $V_h$, with
$ norm(f)_(-1,h)=sup_(0!=w_h in V_h)
    frac(abs(⟨f,w_h⟩),norm(w_h)_1). $ <eq-dual>

The following estimates are assumed with constants independent of $h$:
$ norm(nabla w_h)_(L^4)&<=C norm(w_h)_1^(1/2) norm(A_h w_h)^(1/2), \
  norm(w_h)_infinity&<=C norm(w_h)^(1/2) norm(A_h w_h)^(1/2), \
  norm(w_h)_1+norm(w_h)_infinity&<=C h^(-1) norm(w_h), \
  norm(A_h w_h)&<=C h^(-2) norm(w_h). $ <eq-discrete>
The first two are discrete Sobolev interpolation estimates; see @LMW2021, Lemma 3.2, for a derivation under suitable finite element hypotheses. Their uniform validity is an explicit spatial assumption here.

The two-dimensional Sobolev and Ladyzhenskaya inequalities imply
$ norm(B_h (a,b))_(-1,h)&<=C norm(a)_1 norm(b)_1, \
  norm(B_h (d,x)+B_h (x,d))_(-1,h)
    &<=C (norm(x)_infinity+norm(nabla x)_(L^4)) norm(d), \
  norm(B_h (d,d))_(-1,h)
    &<=C norm(d)_(L^4)^2<=C norm(d) norm(d)_1. $ <eq-convection>
For the second line, use
$ abs(b(d,x,w))<=norm(d) norm(nabla x)_(L^4) norm(w)_(L^4), quad
  abs(b(x,d,w))<=norm(x)_infinity norm(d) norm(w)_1. $
The latter follows by integration by parts. The last line of @eq-convection uses
$b(d,d,w)=-((d dot nabla)w,d)$; exact divergence freedom is essential at this point.

== Explicit semidiscrete hypotheses

Let $u(t) in V_h$ solve
$ u'(t)+A_h u(t)+B_h (u(t),u(t))=0, quad u(0)=P_h v^0. $ <eq-semidiscrete>
Set $gamma=1/T$ and $s(t)=e^(-gamma t)$. Since $b(u,u,u)=0$, the exact auxiliary variable satisfies $s'+gamma s=0$ and $s(0)=1$.

We assume the following smooth-data estimates, uniformly in $h$:
$ sup_(0<=t<=T)
    (norm(u(t))_1+norm(A_h u(t))+norm(u'(t)))<=C, $ <eq-regularity>
$ norm(u'(t))_1<=C sigma(t)^(-1/2), quad
  norm(u''(t))_1<=C sigma(t)^(-3/2), quad
  sigma(t)=min{1,t}, quad t>0, $ <eq-weighted>
$ sup_(0<=t<=T) norm(v(t)-u(t))<=C h^2. $ <eq-spatial>
These are hypotheses of the corrected theorem, not consequences of membership in a finite-dimensional space. Smooth-data semidiscrete estimates of this type are part of the spatial analysis; see, for example, @HS2007, Theorem 3.2. The Chapter 2 statements in the original source concern a coupled problem and do not, merely by a change of notation, establish these premises for every finite element family.

In particular, $norm(A_h u)$ is the discrete second-order norm. A general continuous, piecewise-polynomial finite element function need not lie in global $H^2 (Omega)^2$. We do not assign it such a norm.

For completeness, the initial projection is compatible with @eq-regularity if the Stokes–Ritz projection satisfies
$ norm(v^0-R_h v^0)<=C h^2 norm(v^0)_(H^2). $
Indeed, $A_h R_h v^0=P_h A v^0$ and $P_h v^0-R_h v^0=P_h (v^0-R_h v^0)$, so
$ norm(A_h P_h v^0)
  &<=C h^(-2) norm(P_h v^0-R_h v^0)+norm(P_h A v^0) \
  &<=C norm(v^0)_(H^2). $ <eq-initial-projection>
The maximum-norm bound at time zero then follows from @eq-discrete; no blanket $L^infinity$ stability of $P_h$ is needed. The weights in @eq-weighted are retained because spatial $H^2$ regularity alone does not remove initial singularities in all time derivatives.

== Graded time mesh and the unchanged scheme

Let $0=t_0<t_1<dots<t_N=T$, $k_n=t_n-t_(n-1)$, $m_n=(t_n+t_(n-1))/2$, $r_n=k_n/k_(n-1)$, and $tau=max_n k_n$. Assume
$ k_1=k_2=delta ≍ T(tau/T)^kappa, quad
  k_n ≍ tau (t_(n-1)/T)^alpha quad (n>=3), \
  kappa=1/(1-alpha), quad 1/2<alpha<1. $ <eq-grid>
Adjacent step ratios have positive upper and lower bounds independent of $N$, including at the final step. Consequently $t_n ≍ t_(n-1) ≍ t_(n-2)$ for $n>=3$. Here $≍$ denotes two-sided comparison by fixed constants. Because $tau$ is the actual largest step, @eq-grid uses comparison, rather than an exact identity, for $delta$.

Define
$ partial_n w^n=(w^n-w^(n-1))/k_n, quad
  overline(w)^n=(w^n+w^(n-1))/2, \
  tilde(w)^n=(1+r_n/2)w^(n-1)-(r_n/2)w^(n-2). $ <eq-time-notation>
Exact nodal values are denoted $u_n=u(t_n)$ and $s_n=s(t_n)$; the same averages and extrapolations apply to them. In particular $overline(u)^n$ is distinct from $u(m_n)$.

Initialize $U^0=P_h v^0$, $S^0=1$. The two backward-Euler SAV startup steps are
$ cases(
  partial_n U^n+A_h U^n+beta_n S^n B_h (U^(n-1),U^(n-1))=0,
  partial_n S^n+gamma S^n=beta_n b(U^(n-1),U^(n-1),U^n),
) \
  beta_n=e^(gamma t_n), quad 1<=n<=2. $ <eq-be>
#block(breakable: false)[
For $n>=3$, use the original CN–SAV scheme
$ cases(
  partial_n U^n+A_h overline(U)^n+beta_n overline(S)^n B_h (tilde(U)^n,tilde(U)^n)=0,
  partial_n S^n+gamma overline(S)^n=beta_n b(tilde(U)^n,tilde(U)^n,overline(U)^n),
) \
  beta_n=e^(gamma m_n). $ <eq-cn>
]
In both cases $1<=beta_n<=e$. The unknown pair lies in $V_h times RR$.

#statement("Theorem", title: [Corrected smooth-data result])[
Assume @eq-data, @eq-discrete, @eq-regularity–@eq-spatial, and @eq-grid. There exist constants $tau_0>0$, $c_*>0$, and $C>0$, independent of $h,tau,n$, such that, if
$ tau<=tau_0, quad tau^2<=c_* h, $ <eq-coupling>
the solution of @eq-be–@eq-cn satisfies
$ max_(0<=n<=N)
    (norm(u_n-U^n)+abs(s_n-S^n))<=C tau^2, $ <eq-time-result>
$ max_(0<=n<=N) norm(v(t_n)-U^n)<=C(h^2+tau^2). $ <eq-total-result>
It also satisfies nodal strong stability,
$ max_(0<=n<=N)
    (norm(U^n)_1+norm(U^n)_infinity+abs(S^n))<=C, $ <eq-strong-nodes>
and
$ sum_(n=1)^2 k_n norm(A_h U^n)^2
  +sum_(n=3)^N k_n norm(A_h overline(U)^n)^2 \
  +sum_(n=1)^N k_n (norm(partial_n U^n)^2+abs(partial_n S^n)^2)<=C. $ <eq-strong-sums>
The constants may depend on the problem data, $T$, the spatial constants, $alpha$, and the mesh-comparison constants.

For arbitrary positive time steps, independently of @eq-coupling, the velocity–scalar system has a unique solution at each step and obeys the energy identities in @prop-energy. The relation @eq-coupling is a sufficient condition for the strong stability and convergence proof, not a claimed necessary condition for the numerical method.
] <thm-main>

The proof occupies @sec-energy–@sec-strong. The original grading range $alpha in (3/4,1)$ is included in @eq-grid. The endpoint $alpha=1/2$ is not covered by the present summation argument.

= Corrected energy identities and solvability <sec-energy>

#statement("Proposition", title: [Unconditional joint energy stability])[
Let $cal(H)^n=norm(U^n)^2+abs(S^n)^2$. On the startup steps,
$ cal(H)^n-cal(H)^(n-1)
  +norm(U^n-U^(n-1))^2+abs(S^n-S^(n-1))^2 \
  +2k_n norm(U^n)_1^2+2gamma k_n abs(S^n)^2=0,
  quad 1<=n<=2. $ <eq-energy-be>
For $n>=3$,
$ cal(H)^n-cal(H)^(n-1)
  +2k_n norm(overline(U)^n)_1^2+2gamma k_n abs(overline(S)^n)^2=0. $ <eq-energy-cn>
In particular $cal(H)^n<=norm(P_h v^0)^2+1$. Each step has a unique solution in $V_h times RR$.
] <prop-energy>

#proof[
Test the velocity equation by $2k_n U^n$ and the scalar equation by $2k_n S^n$ on the first two steps. The two nonlinear contributions cancel. The identity
$ 2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2 $
gives @eq-energy-be. For the CN steps, test with $2k_n overline(U)^n$ and $2k_n overline(S)^n$, and use $2(a-b,(a+b)/2)=norm(a)^2-norm(b)^2$. This gives @eq-energy-cn.

With the previous values fixed, each step is linear in the current velocity and scalar. The difference $(W,Z)$ of two candidate solutions satisfies, after testing its two equations,
$ k_n^(-1)(norm(W)^2+abs(Z)^2)
   +theta norm(W)_1^2+theta gamma abs(Z)^2=0, $
where $theta=1$ on startup steps and $theta=1/2$ on CN steps. Thus $W=0$, $Z=0$. Injectivity of the finite-dimensional square system implies existence and uniqueness.
]

= Corrected consistency equations <sec-consistency>

== Residual signs and the omitted coefficient defect

For $n>=3$, set $X_n=tilde(u)^n$, $W_n=overline(u)^n$. Substitution of the exact semidiscrete solution into @eq-cn gives the residuals
$ R_v^n=partial_n u_n+A_h W_n+c_n B_h (X_n,X_n), \
  R_s^n=partial_n s_n+gamma overline(s)^n-beta_n b(X_n,X_n,W_n), \
  c_n=beta_n overline(s)^n=cosh(gamma k_n/2). $ <eq-cn-residual>
To identify the original errors exactly, retain the original definitions
$ cal(E)_1^n&=partial_n u_n-u'(m_n), \
  cal(E)_2^n&=B_h (X_n,X_n)-B_h (u(m_n),u(m_n)), \
  cal(E)_3^n&=partial_n s_n-s'(m_n), \
  cal(E)_4^n&=-beta_n b(X_n,X_n,W_n), \
  cal(E)_5^n&=A_h u(m_n)-A_h W_n, \
  cal(E)_6^n&=gamma(s(m_n)-overline(s)^n). $ <eq-old-definitions>
The correct identities are
$ R_v^n=cal(E)_1^n+cal(E)_2^n-cal(E)_5^n+cal(E)_7^n, quad
  R_s^n=cal(E)_3^n+cal(E)_4^n-cal(E)_6^n, $ <eq-corrected-residuals>
where the missing term is
$ cal(E)_7^n=(c_n-1)B_h (X_n,X_n)
  =lr((cosh(gamma k_n/2)-1)) B_h (X_n,X_n). $ <eq-missing>
It is of second order, but is required in an exact consistency identity. The ratio $overline(s)^n/s(m_n)$ cannot be replaced by one. There is no corresponding startup factor because $s_n e^(gamma t_n)=1$.

== Integral remainder formulas

All identities below hold for sufficiently differentiable functions with values in a finite-dimensional space, using Bochner integrals. Let $a=t_(n-1)$, $b=t_n$, $c=t_(n-2)$, $k=b-a$, $ell=a-c$, and $m=(a+b)/2$. Direct integration gives
$ frac(f(b)-f(a),k)-f'(b)
   =-1/k integral_a^b (t-a) f''(t) dif t, $ <eq-euler-kernel>
$ f(m)-frac(f(a)+f(b),2)
  =-1/2 lr((integral_a^m (t-a) f''(t) dif t
                   +integral_m^b (b-t) f''(t) dif t)), $ <eq-midpoint-kernel>
$ frac(f(a)+f(b),2)-1/k integral_a^b f(t) dif t
  =1/(2k) integral_a^b (t-a)(b-t) f''(t) dif t, $ <eq-trap-kernel>
$ 1/k integral_a^b f(t) dif t-f(m)
  =1/(2k) lr((integral_a^m (t-a)^2 f''(t) dif t
                 +integral_m^b (b-t)^2 f''(t) dif t)), $ <eq-average-kernel>
#block(breakable: false)[
and
$ (1+k/(2ell))f(a)-k/(2ell)f(c)-f(m) \
  =-k/(2ell) integral_c^a (t-c)f''(t) dif t
    -integral_a^m (m-t)f''(t) dif t. $ <eq-extrap-kernel>
]
Both contributions in @eq-extrap-kernel have negative signs. These formulas replace the pointwise Taylor remainders in the original proof and require no common mean-value point for all vector components. The estimates below use second time derivatives and the integral equation, without assuming a new pointwise bound on $u'''$.

== Residual bounds without third time derivatives

Write $u_"av"^n=k_n^(-1)integral_(t_(n-1))^(t_n)u(t) dif t$, with an analogous definition of $s_"av"^n$, and set $F(t)=B_h (u(t),u(t))$. Integrating @eq-semidiscrete and $s'+gamma s=0$ yields, for $1<=n<=2$,
$ R_v^n&=A_h (u_n-u_"av"^n)+B_h (u_(n-1),u_(n-1))
       -1/k_n integral_(t_(n-1))^(t_n)F(t) dif t, \
  R_s^n&=gamma(s_n-s_"av"^n)-beta_n b(u_(n-1),u_(n-1),u_n). $ <eq-be-integral>
For $n>=3$,
$ R_v^n&=A_h (W_n-u_"av"^n)+c_n B_h (X_n,X_n)
       -1/k_n integral_(t_(n-1))^(t_n)F(t) dif t, \
  R_s^n&=gamma(overline(s)^n-s_"av"^n)-beta_n b(X_n,X_n,W_n-X_n). $ <eq-cn-integral>
The last identity uses $b(X_n,X_n,X_n)=0$.

#statement("Lemma", title: [Smooth-data consistency])[
Define $rho_n^2=norm(R_v^n)_(-1,h)^2+abs(R_s^n)^2$. Under the hypotheses of @thm-main,
$ rho_1+rho_2<=C delta^(1/2), quad
  rho_n<=C k_n^2 sigma(t_(n-2))^(-3/2) quad (n>=3), $ <eq-rho>
and
$ sum_(n=1)^N k_n rho_n^2<=C tau^4. $ <eq-rho-sum>
] <lem-consistency>

#proof[
For $0<=a<=b<=2delta$, @eq-weighted gives
$ norm(u(b)-u(a))_1
   <=C integral_a^b sigma(t)^(-1/2) dif t<=C delta^(1/2). $
The uniform $H^1$ bound, the first line of @eq-convection, and @eq-be-integral therefore bound $R_v^n$ by $C delta^(1/2)$ in the dual norm. For the scalar residual, use
$b(u_(n-1),u_(n-1),u_n)=b(u_(n-1),u_(n-1),u_n-u_(n-1))$.
The scalar quadrature defect is $O(delta)$ and the last difference is $O(delta^(1/2))$ in $H^1$. This proves the startup bound.

For $n>=3$, the mesh comparisons and @eq-midpoint-kernel–@eq-extrap-kernel yield
$ norm(X_n-u(m_n))_1+norm(W_n-u(m_n))_1
  +norm(W_n-u_"av"^n)_1 \
  <=C k_n^2 sigma(t_(n-2))^(-3/2). $ <eq-interpolation-defects>
Also
$ F''(t)=B_h (u''(t),u(t))+2B_h (u'(t),u'(t))+B_h (u(t),u''(t)), $
hence
$ norm(F''(t))_(-1,h)
  <=C lr((sigma(t)^(-3/2)+sigma(t)^(-1)))
  <=C sigma(t)^(-3/2). $ <eq-F-second>
Split the velocity residual into
$ R_v^n=&A_h (W_n-u_"av"^n)+(c_n-1)B_h (X_n,X_n) \
  &+B_h (X_n,X_n)-F(m_n)
     +F(m_n)-1/k_n integral_(t_(n-1))^(t_n) F(t) dif t. $ <eq-rv-split>
Since $norm(A_h w_h)_(-1,h)=norm(w_h)_1$, the first term is controlled by @eq-interpolation-defects. The second is $O(k_n^2)$ because $c_n-1=O(k_n^2)$ and $X_n$ is uniformly bounded in $H^1$. The third is bounded by the $H^1$ interpolation defect, and the fourth follows from @eq-average-kernel and @eq-F-second. The scalar identity in @eq-cn-integral is controlled by the same defects and the smoothness of $s$. This proves @eq-rho.

Finally, $kappa>2$ implies $delta^2<=C tau^4$. Using the mesh comparisons, with constants also depending on $T$,
$ sum_(n=3)^N k_n rho_n^2
  &<=C sum_(n=3)^N k_n^5 sigma(t_(n-2))^(-3) \
  &<=C tau^4 integral_(t_2)^T sigma(t)^(4alpha-3) dif t<=C tau^4. $ <eq-graded-sum>
The integral is uniformly finite because $4alpha-3>-1$. The startup contribution is bounded by $C delta^2$, proving @eq-rho-sum.
]

= Replacement of the nonlinear error proof <sec-error>

== Joint velocity–scalar cancellation

Let
$ e^n=u_n-U^n, quad z^n=s_n-S^n, quad
  E_n=norm(e^n)^2+abs(z^n)^2. $ <eq-errors>
The initial errors vanish. To treat both methods at once, define the following exact and numerical arguments:
$ (X_n,Y_n,q_n,Q_n,zeta_n,Sigma_n)
 =cases(
 (u_(n-1),U^(n-1),u_n,U^n,s_n,S^n) & quad 1<=n<=2,
 (tilde(u)^n,tilde(U)^n,overline(u)^n,overline(U)^n,overline(s)^n,overline(S)^n) & quad n>=3.
 ) $ <eq-unified-arguments>
Thus $e_*^n=q_n-Q_n$ and $z_*^n=zeta_n-Sigma_n$ are nodal errors on startup steps and midpoint errors thereafter. Let
$ d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n), quad
  G_n=B_h (Y_n,Y_n). $ <eq-D-definition>
The exact residual equations minus the numerical equations give
$ partial_n e^n+A_h e_*^n
   &=R_v^n-beta_n zeta_n D_n-beta_n z_*^n G_n, \
  partial_n z^n+gamma z_*^n
   &=R_s^n+beta_n ⟨D_n,q_n⟩+beta_n ⟨G_n,e_*^n⟩. $ <eq-error-equations>
Here the residuals are those in @eq-be-integral and @eq-cn-integral. These equations keep the velocity and scalar errors together.

Testing with $2k_n e_*^n$ and $2k_n z_*^n$, respectively, cancels the two terms containing $z_*^n ⟨G_n,e_*^n⟩$. Consequently,
$ E_n-E_(n-1)+J_n
  +2k_n norm(e_*^n)_1^2+2gamma k_n abs(z_*^n)^2 \
  =2k_n lr((⟨R_v^n,e_*^n⟩+R_s^n z_*^n
     -beta_n zeta_n ⟨D_n,e_*^n⟩
     +beta_n z_*^n ⟨D_n,q_n⟩)), $ <eq-joint>
where
$ J_n=cases(
  norm(e^n-e^(n-1))^2+abs(z^n-z^(n-1))^2 & quad 1<=n<=2,
  0 & quad n>=3.
) $
The exact quantities satisfy $norm(q_n)_1+abs(zeta_n)<=C$. By the dual norm and Young's inequality, with the positive damping coefficient $gamma$,
$ E_n-E_(n-1)+J_n
  +k_n norm(e_*^n)_1^2+gamma k_n abs(z_*^n)^2 \
  <=C k_n lr((rho_n^2+norm(D_n)_(-1,h)^2)). $ <eq-error-energy>
This is the replacement for the separate, nonclosing velocity and scalar estimates in the original argument. No numerical $H^1$ bound has been assumed.

== Two startup steps

#block(breakable: false)[
#statement("Lemma", title: [Startup error])[
For sufficiently small $delta$,
$ max_(1<=j<=2) E_j
  +delta sum_(j=1)^2 lr((norm(e^j)_1^2+gamma abs(z^j)^2))
  <=C delta^2. $ <eq-startup-error>
This estimate does not require a relation between $delta$ and $h$.
] <lem-startup>
]

#proof[
At the first step, $D_1=0$ because $U^0=u_0$. Equations @eq-error-energy and @eq-rho yield
$ E_1+delta norm(e^1)_1^2+gamma delta abs(z^1)^2<=C delta^2. $
In particular $norm(e^1)_1<=C delta^(1/2)$. Since $u_1$ is uniformly bounded in $H^1$, so is $U^1=u_1-e^1$. At the second step,
$ D_2=B_h (e^1,u_1)+B_h (U^1,e^1), quad
  norm(D_2)_(-1,h)<=C delta^(1/2), $
by the first inequality of @eq-convection. A second application of @eq-error-energy gives
$ E_2+delta norm(e^2)_1^2+gamma delta abs(z^2)^2
  <=E_1+C delta^2. $
Adding the two step inequalities proves @eq-startup-error.
]

== Nonlinear induction with a fixed bound

For $n>=3$, the uniform semidiscrete bounds and the bounded ratios give
$ norm(X_n)_1+norm(A_h X_n)<=C, quad
  norm(X_n)_infinity+norm(nabla X_n)_(L^4)<=C. $ <eq-background>
The latter follows from @eq-discrete and Poincaré's inequality. Since $d_n=tilde(e)^n$,
$ D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n). $ <eq-D-split>
Using @eq-convection,
$ norm(D_n)_(-1,h)<=C norm(d_n)+C norm(d_n) norm(d_n)_1. $ <eq-D-bound>
The last term is the quadratic error contribution omitted by the original closure.

#statement("Lemma", title: [Joint temporal error])[
Under the hypotheses and mesh condition of @thm-main,
$ max_(0<=n<=N) E_n
  +delta sum_(n=1)^2 lr((norm(e^n)_1^2+gamma abs(z^n)^2)) \
  +sum_(n=3)^N k_n lr((norm(overline(e)^n)_1^2+gamma abs(overline(z)^n)^2))
  <=C tau^4. $ <eq-joint-result>
] <lem-temporal>

#proof[
We specify the order of choosing the constants to avoid a circular argument. Suppose, for the moment, that
$ E_j<=M tau^4 quad "for " 0<=j<=n-1. $ <eq-induction>
Bounded extrapolation coefficients and @eq-discrete give
$ norm(d_n)<=C_r sqrt(M) tau^2, quad
  norm(d_n)_1<=C_I C_r sqrt(M) tau^2/h. $ <eq-inverse-error>
If $C_I C_r sqrt(M)c_*<=1$, then @eq-coupling implies $norm(d_n)_1<=1$. On this fixed set, @eq-D-bound becomes
$ norm(D_n)_(-1,h)^2
    <=C norm(d_n)^2<=C(E_(n-1)+E_(n-2)), $ <eq-D-closed>
where the new constant is independent of $M$. Dropping the nonnegative terms in @eq-error-energy yields
$ E_n<=E_(n-1)+C k_n (E_(n-1)+E_(n-2))+C k_n rho_n^2. $ <eq-recursion>
Let $F_n=max_(0<=j<=n) E_j$. Then
$ F_n<=(1+C k_n)F_(n-1)+C k_n rho_n^2. $
Iteration and $product_(j=3)^n (1+C k_j)<=e^(C T)$ give
$ F_n<=e^(C T)lr((F_2+C sum_(j=3)^n k_j rho_j^2))
      <=C_G tau^4, $ <eq-gronwall>
by @lem-startup, $delta^2<=C tau^4$, and @lem-consistency. The constant $C_G$ uses the fixed bound $norm(d_j)_1<=1$ and is independent of $M$.

Choose $M$ larger than twice $C_G$ and twice the startup constant in $F_2<=C_0 tau^4$. Then choose $c_*>0$ such that $C_I C_r sqrt(M)c_*<=1$, and choose $tau_0$ to meet the startup smallness requirements. The base cases follow from @lem-startup. At each subsequent step, @eq-gronwall improves the induction bound to $E_n<=M tau^4/2$. This proves the uniform estimate for all nodes.

Finally, sum @eq-error-energy. On CN steps, use @eq-D-closed and the established $F_N<=C tau^4$; on the two startup steps, use @lem-startup. The residual contribution is $O(tau^4)$ by @eq-rho-sum, and
$ sum_(n=3)^N k_n norm(D_n)_(-1,h)^2<=C T tau^4. $
The energy telescopes, giving the dissipation terms in @eq-joint-result.
]

= Strong stability and the total error <sec-strong>

#proof[
We complete the proof of @thm-main. Taking square roots in @eq-joint-result gives @eq-time-result. Only now do we use the inverse estimate to obtain numerical strong stability:
$ norm(e^n)_1+norm(e^n)_infinity
  <=C h^(-1) norm(e^n)<=C tau^2/h<=C. $ <eq-nodal-inverse>
The exact solution $u_n$ is uniformly bounded in $H^1$ by @eq-regularity and in $L^infinity$ by @eq-discrete. Thus $U^n=u_n-e^n$ satisfies the velocity part of @eq-strong-nodes. The scalar part already follows from @prop-energy.

For the arguments $Y_n,Q_n,Sigma_n$ in @eq-unified-arguments, bounded step ratios and @eq-strong-nodes imply
$ norm(Y_n)_1+norm(Y_n)_infinity+abs(Sigma_n)<=C, quad
  norm(G_n)<=C norm(Y_n)_infinity norm(Y_n)_1<=C. $ <eq-convection-L2>
The last estimate follows because $B_h (Y_n,Y_n)=P_h ((Y_n dot nabla)Y_n)$ in the exactly divergence-free setting and $P_h$ is an $L^2$ contraction.

The numerical velocity equation can be written
$ partial_n U^n+A_h Q_n+beta_n Sigma_n G_n=0. $
Test with $2k_n A_h Q_n$ and use Young's inequality. One obtains
$ norm(U^n)_1^2-norm(U^(n-1))_1^2+J_(1,n)
  +k_n norm(A_h Q_n)^2<=C k_n norm(G_n)^2<=C k_n, $ <eq-strong-energy>
where $J_(1,n)=norm(U^n-U^(n-1))_1^2$ for $1<=n<=2$ and $J_(1,n)=0$ for $n>=3$. Summing proves the first two sums in @eq-strong-sums, since $norm(U^0)_1<=C$ follows from @eq-regularity.

The velocity equation and @eq-convection-L2 give
$ sum_(n=1)^N k_n norm(partial_n U^n)^2
   <=C sum_(n=1)^N k_n lr((norm(A_h Q_n)^2+norm(G_n)^2))<=C. $
The scalar equation is
$ partial_n S^n=-gamma Sigma_n+beta_n (G_n,Q_n). $
By the energy bound, $norm(Q_n)<=C$, and hence $abs(partial_n S^n)<=C$. Its weighted square sum is bounded by $C T$, completing @eq-strong-sums.

Finally, the spatial estimate @eq-spatial and @eq-time-result give, at every node,
$ norm(v(t_n)-U^n)
  <=norm(v(t_n)-u_n)+norm(e^n)<=C(h^2+tau^2), $
which proves @eq-total-result.
]

The operator stability in @eq-strong-sums concerns $A_h overline(U)^n$ on CN steps. It does not imply a uniform bound for $max_n norm(A_h U^n)$. Indeed, the available inverse estimate gives only
$ norm(A_h U^n)<=C+C tau^2 h^(-2), $
and @eq-coupling does not make this upper bound independent of $h$. No pressure error estimate or error bound for an unspecified continuous-time reconstruction is asserted.

= Weakly divergence-free finite elements <sec-weak>

#block(breakable: false)[
The mixed schemes in the original chapter use the skew form defined in its Chapter 2:
$ b_"sk" (a,b,w)
  &=((a dot nabla)b,w)+1/2((nabla dot a)b,w) \
  &=1/2 lr((((a dot nabla)b,w)-((a dot nabla)w,b))). $ <eq-skew>
]
For a merely weakly divergence-free subspace
$ V_h={w_h in X_h:(nabla dot w_h,q_h)=0 " for all " q_h in Q_h}, $
the abstract operator must therefore be defined by
$ (B_h (a_h,b_h),w_h)=b_"sk" (a_h,b_h,w_h). $ <eq-skew-operator>
This restores the abstract representation of the written mixed scheme. It does not change that mixed scheme. The simpler projected convective derivative in the original abstract equations omits $1/2 P_h ((nabla dot a_h)b_h)$, which generally does not vanish in a weakly divergence-free space.

Assume that the chosen mixed family satisfies the appropriate inf–sup and approximation hypotheses and the versions of @eq-discrete and @eq-regularity–@eq-spatial for @eq-skew-operator. Any Stokes projection estimate must retain the relevant pressure approximation in $H^1 (Omega) slash RR$. Ordinary Taylor–Hood and MINI elements are not examples of the exact inclusion $nabla dot X_h subset Q_h$ stated in the original preliminaries; the needed analytic hypotheses must be checked for the actual spaces.

#statement("Corollary", title: [Weakly divergence-free version])[
Under the preceding assumptions, the conclusions of @thm-main hold for the skew formulation if @eq-coupling is replaced by the sufficient condition
$ tau<=tau_0, quad tau^2<=c_* h^(3/2). $ <eq-weak-condition>
Unconditional joint energy stability and velocity–scalar solvability still hold for arbitrary positive steps.
] <cor-weak>

#proof[
The identity $b_"sk" (a,b,b)=0$ holds for all conforming discrete velocities. Thus the energy identities, consistency estimates, startup estimate, and joint error cancellation are unchanged when $b$ is consistently replaced by $b_"sk"$.

The linear background estimate remains
$ norm(B_h (d,x)+B_h (x,d))_(-1,h)
  <=C (norm(x)_infinity+norm(nabla x)_(L^4)) norm(d). $ <eq-skew-linear>
For $b_"sk" (d,x,w)$, use the second expression in @eq-skew. For $b_"sk" (x,d,w)$, integrate the derivative on $d$ onto $x$ and $w$. Every resulting term is bounded by the right-hand side of @eq-skew-linear times $norm(w)_1$.

The quadratic term instead satisfies
$ abs(b_"sk" (d,d,w))
  &<=C lr((norm(d)_(L^4) norm(d)_1 norm(w)_(L^4)
             +norm(d)_(L^4)^2 norm(w)_1)) \
  &<=C h^(-3/2) norm(d)^2 norm(w)_1, $ <eq-skew-quadratic>
using the two-dimensional inverse estimates $norm(d)_(L^4)<=C h^(-1/2)norm(d)$ and $norm(d)_1<=C h^(-1)norm(d)$, the Sobolev bound for $w$, and $h<=1$. Therefore
$ norm(D_n)_(-1,h)<=C norm(d_n)+C h^(-3/2) norm(d_n)^2. $ <eq-weak-D>
Under @eq-induction, condition @eq-weak-condition makes $h^(-3/2)norm(d_n)$ bounded by a fixed constant when $c_*$ is chosen after $M$. This gives @eq-D-closed with a constant independent of $M$, and the same induction and summation prove @eq-joint-result.

Since $h<=1$, @eq-weak-condition also bounds $tau^2/h$, so the nodal stability argument remains valid. The $L^2$ estimate for the explicit convection becomes
$ norm(B_h (Y_n,Y_n))
  <=C norm(Y_n)_infinity norm(Y_n)_1<=C, $
including the divergence correction in @eq-skew. The proof of @eq-strong-sums and the total error bound is then unchanged.
]

= Consequences for the original conclusions <sec-consequences>

The unconditional joint energy stability statement survives with the corrected squares and gradient norms. The velocity–scalar system is uniquely solvable at each step. The nonlinear closure in §5.3 is replaced by a proved joint estimate. Under the stated spatial premises, the corrected smooth-data error is $O(h^2+tau^2)$ at the time nodes, with the sufficient mesh condition in @eq-coupling or @eq-weak-condition, according to the divergence property of the velocity space. These conditions describe the scope of this proof; no necessity or sharpness is claimed.

The smooth-data startup estimate is $O(delta^2)$ in squared error energy. Accordingly, the step conversion used here is $delta ≲ tau^2$ for $alpha>1/2$. It would be incorrect to claim $delta ≲ tau^4$ throughout that range. The final sum–integral comparison includes mesh-comparability constants, and the exact velocity in the convergence statement is evaluated at $t_n$.

When incorporating this corrigendum into the original source, also correct the second-step scalar residual superscripts to $2$, retain squares on scalar error energies, replace the fixed gradient subscript $2$ by the current index $n$ in the estimates following #raw("eq:ns-temp8"), and estimate $cal(E)_(4,2)^n$ with its actual difference $u(m_n)-overline(u)^n$. The original separate scalar estimate, which is asserted without an active proof in the source, is superseded by @lem-temporal.

The present correction concerns the smooth-data analysis of Chapter 5. It neither supplies numerical results nor uses them as evidence for the replacement theorem. Results for different CN nonlinear discretizations, such as those in @HS2007 and @LMW2021, are not directly transferred to this doubly extrapolated SAV scheme; the temporal argument above is derived for @eq-be–@eq-cn.

#bibliography(bytes(bib-data.text), style: "springer-mathphys", title: [References])


