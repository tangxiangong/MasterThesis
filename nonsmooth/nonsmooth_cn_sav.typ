// Self-contained Typst manuscript. No external packages or bibliography files.
// Compile: typst compile nonsmooth_cn_sav.typ nonsmooth_cn_sav.pdf
// Tested with the Typst 0.15.2 Python package; no LaTeX installation is needed.
// Math: separate scripts from following domain parentheses, e.g. L^infinity (Omega)^2.
// Quotient spaces use 'slash'; '/' is reserved for mathematical fractions.
// Separate a divergence dot from parentheses: 'dot (...)', not the accent 'dot(...)'.
// Fill the optional author metadata and the numerical result cells after running
// the experiments. All numerical entries and plot panels are intentionally blank.
#let paper-title = [Stability and second-order error estimates for a graded Crank–Nicolson SAV finite element method with nonsmooth initial data]
#let authors = ()
#let affiliations = ()
#set document(title: paper-title.text, author: authors)
#set page(
  paper: "a4",
  margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Graded CN–SAV finite elements with nonsmooth initial data]
      line(length: 100%, stroke: 0.35pt + rgb("#aaaaaa"))
    }
  },
)
// #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 11pt, lang: "en")
#set par(justify: true, leading: 0.52em, spacing: 0.7em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show math.equation: set block(above: 0.75em, below: 0.75em)
#set figure(gap: 0.65em)
#let statement(name, title: none, body) = figure(
  body,
  kind: "statement",
  supplement: name,
  caption: title,
  numbering: "1",
  placement: none,
)
#show figure.where(kind: "statement"): it => align(left)[#block(
  breakable: true,
  above: 0.8em,
  below: 0.8em,
)[
  #strong[#it.supplement #context counter(figure.where(kind: "statement")).display(it.numbering)#if it.caption != none { [ (#it.caption.body)] }.] #it.body
]]
#let proof(body) = block(breakable: true, above: 0.45em, below: 0.65em)[
  *Proof.* #body #h(1fr) $square$
]
#let unnum(body) = {
  set math.equation(numbering: none)
  body
}
#let blank = []
#let result-table(columns, headers, rows, caption, lab) = {
  let rendered = figure(
    table(
      columns: columns, align: center + horizon, inset: (x: 5pt, y: 6pt),
      stroke: none,
      table.hline(stroke: 0.6pt),
      table.header(..headers),
      table.hline(stroke: 0.4pt),
      ..rows.flatten(),
      table.hline(stroke: 0.6pt),
    ),
    caption: caption,
    kind: table,
    placement: none,
  )
  [#rendered#lab]
}
#let empty-panel(caption, lab, height: 43mm) = {
  let rendered = figure(
    rect(width: 100%, height: height, stroke: 0.45pt + rgb("#aaaaaa"), fill: none),
    caption: caption,
    placement: none,
  )
  [#rendered#lab]
}

#let bib-data = ```yaml
Original2023:
  type: Thesis
  title: "Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation"
  author: ["唐现功"]
  date: 2023
  note: "Thesis manuscript, Chapter 5; the source title page records a defence date of 25 May 2023."
SXY2018:
  type: Article
  title: "The scalar auxiliary variable (SAV) approach for gradient flows"
  author: ["Shen, Jie", "Xu, Jie", "Yang, Jiang"]
  date: 2018
  page-range: 407-416
  serial-number:
    doi: "10.1016/j.jcp.2017.10.021"
  parent:
    title: "Journal of Computational Physics"
    volume: 353
LS2020:
  type: Article
  title: "Error Analysis of the SAV-MAC Scheme for the Navier–Stokes Equations"
  author: ["Li, Xiaoli", "Shen, Jie"]
  date: 2020
  page-range: 2465-2491
  serial-number:
    doi: "10.1137/19M1288267"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 58
    issue: 5
LLS2022:
  type: Article
  title: "New SAV-pressure correction methods for the Navier–Stokes equations: stability and error analysis"
  author: ["Li, Xiaoli", "Shen, Jie", "Liu, Zhengguang"]
  date: 2022
  page-range: 141-167
  serial-number:
    doi: "10.1090/mcom/3651"
  parent:
    title: "Mathematics of Computation"
    volume: 91
    issue: 333
DMSZ2023:
  type: Article
  title: "A variable time-step IMEX-BDF2 SAV scheme and its sharp error estimate for the Navier–Stokes equations"
  author: ["Di, Yana", "Ma, Yuheng", "Shen, Jie", "Zhang, Jiwei"]
  date: 2023
  page-range: 1143-1170
  serial-number:
    doi: "10.1051/m2an/2023007"
  parent:
    title: "ESAIM: Mathematical Modelling and Numerical Analysis"
    volume: 57
    issue: 3
LMW2021:
  type: Article
  title: "Second-Order Convergence of the Linearly Extrapolated Crank–Nicolson Method for the Navier–Stokes Equations with H¹ Initial Data"
  author: ["Li, Buyang", "Ma, Shu", "Wang, Na"]
  date: 2021
  page-range: 70
  serial-number:
    doi: "10.1007/s10915-021-01588-8"
  parent:
    title: "Journal of Scientific Computing"
    volume: 88
    issue: 3
HillSuli2000:
  type: Article
  title: "Approximation of the global attractor for the incompressible Navier–Stokes equations"
  author: ["Hill, Adrian T.", "Süli, Endre"]
  date: 2000
  page-range: 633-667
  serial-number:
    doi: "10.1093/imanum/20.4.633"
  parent:
    title: "IMA Journal of Numerical Analysis"
    volume: 20
    issue: 4
GuzmanNeilan2018:
  type: Article
  title: "Inf-Sup Stable Finite Elements on Barycentric Refinements Producing Divergence-Free Approximations in Arbitrary Dimensions"
  author: ["Guzmán, Johnny", "Neilan, Michael"]
  date: 2018
  page-range: 2826-2844
  serial-number:
    doi: "10.1137/17M1153467"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 56
    issue: 5
ChangShiue2024:
  type: Article
  title: "Unconditional H²-stability of the Euler implicit/explicit SAV-based scheme for the 2D Navier–Stokes equations with smooth or nonsmooth initial data"
  author: ["Chang, Teng-Yuan", "Shiue, Ming-Cheng"]
  date: 2024
  page-range: e23099
  serial-number:
    doi: "10.1002/num.23099"
  parent:
    title: "Numerical Methods for Partial Differential Equations"
    volume: 40
    issue: 5
LinShiue2025:
  type: Article
  title: "On the unconditional long-time L² stability of the SAV-BDF2 time-stepping schemes for the forced Navier–Stokes equations with nonsmooth initial data"
  author: ["Lin, Quen-Yi", "Shiue, Ming-Cheng"]
  date: 2025
  page-range: 109665
  serial-number:
    doi: "10.1016/j.aml.2025.109665"
  parent:
    title: "Applied Mathematics Letters"
    volume: 171
```

#align(center)[
  #set par(justify: false)
  #text(size: 18pt, weight: "bold", hyphenate: false, paper-title)
  #if authors.len() > 0 {
    v(0.8em)
    authors.join(", ")
  }
  #if affiliations.len() > 0 {
    v(0.35em)
    text(size: 10pt, affiliations.join("; "))
  }
]
#v(0.8em)
#block(inset: (left: 8mm, right: 8mm))[
  #align(center)[*Abstract*]
  We analyze a Crank–Nicolson finite element method for the two-dimensional
  Navier–Stokes equations with both convective velocity factors extrapolated
  and an exponential scalar auxiliary variable (SAV). The initial velocity
  belongs to the solenoidal subspace of $H_0^1 (Omega)^2$, which includes the
  $H^1 ∩ L^infinity$ class without requiring $H^2$ regularity.
  Two backward Euler–SAV steps precede the Crank–Nicolson steps on a mesh
  graded near zero with exponent $alpha in (3/4,1)$. We prove unique
  solvability and unconditional joint energy stability. For exactly
  divergence-free finite elements, sufficiently small time steps give uniform
  nodal $H^1$ stability and second-order temporal convergence with no
  time-step–mesh relation. The proof retains the time dependence in the
  localized error estimate
  $C tau^2 sigma(t_n)^(2alpha-3/2)$, where $sigma(t)=min(1, t)$, and uses a
  Crank–Nicolson resolvent inequality to close the numerical $H^1$ bound.
  The total velocity error is bounded by
  $C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.
  A separate inverse-estimate argument treats weakly divergence-free mixed
  spaces under $tau^2<=c_epsilon h^(1+epsilon)$, for fixed
  $epsilon in (0,1/2]$. Additional maximum-norm and strong Stokes estimates
  are proved under explicitly stated sufficient mesh conditions.
  All consistency and nonlinear estimates are derived in detail using
  integral remainders, the original trilinear form, and joint velocity–scalar
  cancellation. A reproducible numerical study is specified with its
  measured results left for completion.
]
#v(0.3em)
*Keywords:* Navier–Stokes equations; scalar auxiliary variable; Crank–Nicolson;
nonsmooth initial data; graded time mesh; finite element error analysis.

= Introduction <sec-intro>

Linearly implicit methods for incompressible flow offer a useful balance between
computational cost and stability. Their analysis becomes more delicate when the
initial velocity has only $H^1$ spatial regularity. Even in two dimensions,
an $H^1$ initial velocity need not generate bounded higher time derivatives near
$t=0$. A formally second-order formula therefore requires a consistency analysis
that resolves the initial layer.

Scalar auxiliary variable methods provide a way to treat nonlinear terms explicitly
while preserving a discrete energy structure. The approach was developed for
gradient flows by Shen, Xu, and Yang @SXY2018. For incompressible flow,
Li and Shen established a second-order SAV–MAC error analysis for sufficiently
regular solutions under a time-step restriction @LS2020.
Li, Shen, and Liu introduced pressure-correction methods
using the prescribed exponential auxiliary variable and proved unconditional energy
stability, together with a rigorous error analysis of their first-order method
@LLS2022. Variable-step SAV error analysis has also been developed for an IMEX–BDF2
discretization with periodic boundary conditions @DMSZ2023.

For nonsmooth initial data, the finite element analysis of Hill and Süli supplies
the time-weighted spatial approximation estimate that is used below @HillSuli2000.
The closest Crank–Nicolson result is due to Li, Ma, and Wang @LMW2021.
Their method uses two semi-implicit Euler steps and a locally refined temporal mesh.
In the subsequent convective term, the advecting velocity is extrapolated while
the transported velocity is evaluated at the current midpoint. They prove
second-order temporal convergence for solenoidal $H^1$ initial data without a
time-step–mesh coupling. The present method has a different nonlinear structure:
both velocity factors are extrapolated, and the SAV equation supplies the energy
cancellation. The earlier convergence theorem therefore does not directly apply
to this discretization.

Nonsmooth-data stability of SAV methods has already been studied. Chang and Shiue
analyze Euler implicit/explicit SAV methods with regularization steps
@ChangShiue2024, while Lin and Shiue study long-time stability of SAV–BDF2 methods
for nonsmooth data @LinShiue2025. These results motivate a distinction that is
essential here: an unconditional energy identity does not, by itself, provide a
uniform second-order error estimate for an explicitly extrapolated nonlinearity.

The principal result of this paper is second-order temporal convergence
and uniform nodal $H^1$ stability for exactly divergence-free finite elements,
with sufficiently small time steps independent of the spatial mesh. We retain
the notation and proof organization of Chapter 5 of the underlying thesis
@Original2023: consistency estimates, an energy estimate for the temporal
error, and discrete Gronwall. The initial-layer regularity changes the
consistency weight from $sigma(t)^(-3/2)$ to $sigma(t)^(-2)$.
The same grading condition $alpha>3/4$ controls this stronger singularity.

The additional step is to retain the localized error estimate
$norm(bold(e)_(bold(v))^n)+abs(e_S^n)
<=C tau^2 sigma(t_n)^(2alpha-3/2)$ until the numerical $H^1$ estimate is
closed. The Crank–Nicolson resolvent is contractive in the discrete $H^1$
norm and maps a dual-norm forcing into that norm with a uniform bound after
multiplication by the time step. The localized error makes the nonlinear
forcing summable without time-step weights. Its contribution is $O(tau)$,
which closes an induction with a bound selected before the time step.
No inverse estimate is used in this argument.

The proof applies to the original divergence inclusion
$nabla dot bold(X)_h subset Q_h$. For general mixed spaces with only weak
divergence freedom, we also provide a history-dependent error criterion
and an inverse-estimate theorem under
$tau^2<=c_epsilon h^(1+epsilon)$, with fixed $epsilon in (0,1/2]$.
The additional condition $tau^2<=c_*h$ in the exactly divergence-free case
is used only for the further maximum-norm and strong Stokes estimates,
not for the principal temporal convergence and nodal $H^1$ result.

The paper is organized as follows. @sec-space states the spatial framework
and semidiscrete estimates. @sec-scheme gives the graded mesh, the SAV method
and its implementation. @sec-main states the principal convergence result
and the additional estimates. @sec-consistency follows the original
differentiated-equation consistency argument. @sec-error establishes the
joint error identity, the nonlinear estimate in the original symbols,
and the resolvent induction; it also presents the mixed-space extension.
@sec-strong proves the further strong estimates under their stated
conditions. @sec-numerics specifies the numerical experiments.
A complete weighted semidiscrete smoothing proof is given in @sec-appendix.

= Functional setting and spatial approximation <sec-space>

== Continuous problem and notation

Let $Omega subset RR^2$ be a bounded polygonal domain for which the Dirichlet
Stokes problem has the regularity estimate
$norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(f)$.
We consider the unforced Navier–Stokes equations
$
  cases(
    partial_t bold(v) - nu Delta bold(v) + (bold(v) dot nabla)bold(v) + nabla p = 0 & "in " Omega times (0,T],
    nabla dot bold(v) = 0 & "in " Omega times (0,T],
    bold(v) = 0 & "on " partial Omega times (0,T],
    bold(v)(0)=bold(v)^0 & "in " Omega,
  )
$ <eq-pde>
where $nu>0$ and $T>0$ are fixed. The choice $nu=1$ recovers the
viscosity normalization of the original chapter. Define
$
  bold(X)=H_0^1 (Omega)^2, quad
  Q=L_0^2 (Omega), quad
  dot(bold(X))={bold(v) in bold(X): nabla dot bold(v)=0}.
$ <eq-spaces>
Throughout, $bold(v)^0 in dot(bold(X))$. The subclass $dot(bold(X)) ∩ L^infinity (Omega)^2$
is covered without an additional argument.

We write $(dot,dot)$ for the $L^2$ inner product,
$norm(bold(v))=norm(bold(v))_(L^2)$, and $norm(bold(v))_1=norm(nabla bold(v))$.
Poincaré's inequality makes the latter equivalent to the $H^1$ norm on $bold(X)$.
All constants are independent of the spatial mesh size and the time steps.
They may depend on $Omega,T,nu$, the initial $H^1$ norm, the fixed grading
parameter, and the uniform spatial approximation constants.
Constants in the weakly divergence-free result may also depend on the fixed
number $epsilon$.

For $a,b,c in bold(X)$, set
$
  b(a,b,c)
  =1/2 (( (a dot nabla)b,c)-((a dot nabla)c,b))
  =((a dot nabla)b,c)+1/2 ((nabla dot a)b,c).
$ <eq-trilinear>
Thus $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$ for every $a in bold(X)$.
If $a$ is exactly divergence-free, this reduces to the ordinary convective form.

== Finite element assumptions

Let $bold(X)_h times Q_h subset bold(X) times Q$ be a fixed-degree conforming mixed finite
element family on shape-regular, quasi-uniform triangulations.
The following properties are imposed uniformly in $h$.

+ *Inverse and inf-sup estimates.* The usual two-dimensional inverse estimates
  hold, and the mixed pair has an inf-sup constant bounded away from zero.
+ *Fortin approximation.* There is a projection $Pi_h:bold(X)->bold(X)_h$ satisfying
  $(nabla dot (Pi_h bold(v)-bold(v)),q_h)=0$ for every $q_h in Q_h$, with
  $
    norm(bold(v)-Pi_h bold(v))+h norm(bold(v)-Pi_h bold(v))_1
    <=C h^s norm(bold(v))_(H^s), quad s=1,2,
  $ <eq-fortin-approx>
  and $norm(Pi_h bold(v))_(W^(1,q))<=C_q norm(bold(v))_(W^(1,q))$
  for the finite exponents required below, in particular $q=2,4$.
+ *Pressure and Stokes approximation.* The pressure space has its standard
  first-order $L^2$ approximation property for $H^1$ pressures. The velocity
  component $R_h (bold(v),pi)$ of the mixed Stokes projection satisfies
  $
    norm(bold(v)-R_h (bold(v),pi))+h norm(bold(v)-R_h (bold(v),pi))_1
    <=C h^2 (norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR))
  $ <eq-stokes-approx>
  for solenoidal $bold(v) in H^2 ∩ bold(X)$ and $pi in H^1 slash RR$.
  The pressure requirement can be omitted in the exactly divergence-free
  velocity formulation.

Define
$ dot(bold(X))_h={bold(v)_h in bold(X)_h:(nabla dot bold(v)_h,q_h)=0 " for every " q_h in Q_h}. $ <eq-Vh>
The principal theorem uses the original divergence inclusion
$ nabla dot bold(X)_h subset Q_h. $ <eq-original-divergence-inclusion>
If $bold(v)_h in dot(bold(X))_h$, choosing
$q_h=nabla dot bold(v)_h$ gives $norm(nabla dot bold(v)_h)^2=0$.
Thus @eq-original-divergence-inclusion implies
$dot(bold(X))_h subset dot(bold(X))$. The proof of the principal theorem
requires this exact divergence freedom. A separate theorem below treats
the more general weakly divergence-free setting.
The standard Taylor–Hood family is weakly divergence-free under the stated
mesh and projection hypotheses; it should not be treated as exactly
divergence-free. Divergence-free pairs on barycentric refinements provide
examples of the exactly divergence-free setting, subject to the approximation assumptions
above @GuzmanNeilan2018.

Let $bb(P)_h:L^2 (Omega)^2->dot(bold(X))_h$ denote the orthogonal projection and define
$
  (A_h bold(v)_h,bold(w)_h)=(nabla bold(v)_h,nabla bold(w)_h), quad
  (B_h (a_h,b_h),bold(w)_h)=b(a_h,b_h,bold(w)_h).
$ <eq-operators>
Here $B_h$ is the discrete Riesz representation of the original mixed
trilinear form $b$, used to write that same weak formulation as an equation
in $dot(bold(X))_h$. For a weakly divergence-free space it includes the
divergence correction in @eq-trilinear.

The discrete dual norm is
$
  norm(f)_(-1,h)
  =sup_(0!=bold(v)_h in dot(bold(X))_h) abs(lr(⟨f,bold(v)_h⟩))/norm(bold(v)_h)_1.
$ <eq-dual>
In particular, $norm(A_h bold(v)_h)_(-1,h)=norm(bold(v)_h)_1$.
The hypotheses imply
$ norm(bb(P)_h bold(v))_1<=C norm(bold(v))_1, quad bold(v) in dot(bold(X)), $ <eq-Ph-stable>
and
$
  norm(bold(v)_h)_1<=C h^(-1)norm(bold(v)_h), quad
  norm(A_h bold(v)_h)<=C h^(-1)norm(bold(v)_h)_1<=C h^(-2)norm(bold(v)_h).
$ <eq-inverse>
For completeness, @eq-Ph-stable follows by taking a divergence-preserving
first-order approximant $bold(v)_I in dot(bold(X))_h$, using
$norm(bb(P)_h bold(v)-bold(v)_I)<=norm(bold(v)-bold(v)_I)$, and then applying @eq-inverse
and @eq-fortin-approx.

#statement([Lemma], title: [Discrete interpolation and convection estimates])[
  Under the spatial hypotheses, the discrete Sobolev inequalities
  $
    norm(nabla bold(v)_h)_(L^4)
    <=C norm(bold(v)_h)_1^(1/2)norm(A_h bold(v)_h)^(1/2), quad
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/2)norm(A_h bold(v)_h)^(1/2)
  $ <eq-discrete-GN>
  hold. Moreover,
  $ norm(B_h (a,b))_(-1,h)<=C norm(a)_1 norm(b)_1, $ <eq-B111>
  $
    norm(B_h (d,x)+B_h (x,d))_(-1,h)
    <=C (norm(x)_(L^infinity)+norm(nabla x)_(L^4))norm(d),
  $ <eq-B-linear>
  and
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <= C lr(
      (norm(a)^(1/2)norm(a)_1^(1/2)norm(b)_1^(1/2)
        +norm(a)_1 norm(b)^(1/2))
    )norm(A_h b)^(1/2).
  $ <eq-B-L2>
  For $0<h<=1$, the purely quadratic term satisfies
  $
    norm(B_h (d,d))_(-1,h)<=C h^(-1)norm(d)^2
    quad "if " dot(bold(X))_h subset dot(bold(X)),
  $ <eq-B-exact>
  whereas for every fixed $epsilon in (0,1/2]$,
  $
    norm(B_h (d,d))_(-1,h)<=C_epsilon h^(-1-epsilon)norm(d)^2
    quad "for general " dot(bold(X))_h.
  $ <eq-B-weak>
] <lem-discrete>

#proof[
  The two interpolation inequalities are the discrete Stokes inequalities of
  Li, Ma, and Wang @LMW2021, Lemma 3.2. We recall the lifting argument under
  the stated hypotheses. Let $(z,pi)$ solve the continuous Stokes problem with
  right-hand side $A_h bold(v)_h$. Its mixed Stokes approximation has velocity $bold(v)_h$,
  and hence
  $
    norm(z-bold(v)_h)+h norm(z-bold(v)_h)_1<=C h^2 norm(A_h bold(v)_h), quad
    norm(z)_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(A_h bold(v)_h).
  $
  Moreover, by @eq-Ph-stable,
  $
    norm(z)_1^2=(A_h bold(v)_h,z)=(A_h bold(v)_h,bb(P)_h z)
    =(nabla bold(v)_h,nabla bb(P)_h z)<=C norm(bold(v)_h)_1 norm(z)_1.
  $
  Split $bold(v)_h=Pi_h z+(bold(v)_h-Pi_h z)$.
  The $W^(1,4)$ stability of $Pi_h$, continuous interpolation, and inverse
  estimates give
  $
    norm(nabla bold(v)_h)_(L^4)
    <=C norm(z)_1^(1/2)norm(z)_(H^2)^(1/2)
    +C h^(-1/2)norm(bold(v)_h-Pi_h z)_1
    <=C norm(bold(v)_h)_1^(1/2)norm(A_h bold(v)_h)^(1/2)
    +C h^(1/2)norm(A_h bold(v)_h).
  $
  The last term is absorbed using @eq-inverse.
  For the second inequality, the continuous two-dimensional
  Gagliardo–Nirenberg inequality and the first inequality give
  $
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/3)norm(nabla bold(v)_h)_(L^4)^(2/3)
    <=C norm(bold(v)_h)^(1/3)norm(bold(v)_h)_1^(1/3)norm(A_h bold(v)_h)^(1/3).
  $
  Now use $norm(bold(v)_h)_1^2=(A_h bold(v)_h,bold(v)_h)<=norm(A_h bold(v)_h)norm(bold(v)_h)$.
  This proof does not require $L^infinity$ stability of either projection.

  We give the nonlinear estimates because the difference between exact and
  weak incompressibility matters here.

  The continuous embeddings $H_0^1->L^4$ and the skew form give @eq-B111.
  For @eq-B-linear, write
  $
    b(d,x,bold(v))
    =1/2 (((d dot nabla)x,bold(v))-((d dot nabla)bold(v),x)).
  $
  Hölder's inequality bounds the two terms by
  $C norm(d)(norm(nabla x)_(L^4)+norm(x)_(L^infinity))norm(bold(v))_1$.
  The identity $b(x,d,bold(v))=-b(x,bold(v),d)$ gives the same bound for the other term.
  The strong estimate @eq-B-L2 follows from
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <=C (norm(a)_(L^4)norm(nabla b)_(L^4)
      +norm(a)_1 norm(b)_(L^infinity))
  $
  and @eq-discrete-GN.

  If $d$ is exactly divergence-free, integration by parts gives
  $
    abs(b(d,d,bold(v)))
    =abs(((d dot nabla)bold(v),d))
    <=norm(d)_(L^4)^2 norm(bold(v))_1
    <=C norm(d)norm(d)_1 norm(bold(v))_1.
  $
  This proves @eq-B-exact by the inverse estimate.

  For a general $d in dot(bold(X))_h$, fix $epsilon in (0,1/2]$ and let
  $r=2/(1-epsilon)$, $q=2/epsilon$. Then
  $1/r+1/2+1/q=1$. The skew form yields
  $
    abs(b(d,d,bold(v)))
    <=C (norm(d)_(L^r)norm(d)_1 norm(bold(v))_(L^q)
      +norm(d)_(L^4)^2 norm(bold(v))_1).
  $
  The continuous two-dimensional interpolation estimate gives
  $
    norm(d)_(L^r)<=C_epsilon norm(d)^(1-epsilon)norm(d)_1^epsilon
    <=C_epsilon h^(-epsilon)norm(d),
  $
  while $norm(bold(v))_(L^q)<=C_epsilon norm(bold(v))_1$.
  The $L^4$ term is bounded by $C h^(-1)norm(d)^2 norm(bold(v))_1$.
  Since $h<=1$, @eq-B-weak follows.
  The endpoint $epsilon=0$ is not included, since it would require
  $H^1->L^infinity$ in two dimensions.
]

== Semidiscrete solution and initial-layer estimates

Let $bold(v)_h (t) in dot(bold(X))_h$ be the exact solution of the finite element
semidiscretization
$
  partial_t bold(v)_h (t)+nu A_h bold(v)_h (t)
  +B_h (bold(v)_h (t),bold(v)_h (t)) & =0, \
                       bold(v)_h (0) & =bb(P)_h bold(v)^0.
$ <eq-semidiscrete>
Its exact scalar companion, with the original chapter's normalization, is
$ S_h (t)=exp(-t/T). $ <eq-scalar-exact>
Skew symmetry gives $b(bold(v)_h (t),bold(v)_h (t),bold(v)_h (t))=0$.
Consequently, the companion scalar satisfies
$ partial_t S_h (t)=-frac(1, T)S_h (t), quad S_h (0)=1. $

#block(breakable: false)[
  #statement([Lemma], title: [Uniform semidiscrete smoothing])[
    Let $bold(v)^0 in dot(bold(X))$ and $sigma(t)=min(1, t)$. Then
    $
      & sup_(0<=t<=T) norm(bold(v)_h (t))_1 \
      & quad+sup_(0<t<=T) sigma(t)^(1/2)
        lr((norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))))<=C,
    $ <eq-smoothing-base>
    $
      norm(partial_t bold(v)_h (t))_1<=C sigma(t)^(-1), quad
      norm(partial_(t t) bold(v)_h (t))_1<=C sigma(t)^(-2), quad 0<t<=T.
    $ <eq-smoothing-high>
    The constants are independent of $h$.
  ] <lem-smoothing>
]

These are the standard semidiscrete initial-layer estimates. The two $H^1$
time-derivative bounds are stated, in the unit-viscosity normalization, in
@LMW2021, Lemma 2.2. A weighted energy proof for the skew formulation
on weakly divergence-free spaces is included in @sec-appendix.
In particular, no uniform bound on $partial_t bold(v)_h (0)$ or $A_h bold(v)_h (0)$ is required.

#statement([Lemma], title: [Semidiscrete spatial error])[
  Under the stated spatial approximation and Stokes regularity hypotheses,
  $
    norm(bold(v)(t)-bold(v)_h (t))+h norm(bold(v)(t)-bold(v)_h (t))_1
    <=C h^2 sigma(t)^(-1/2), quad 0<t<=T.
  $ <eq-spatial-error>
] <lem-spatial>

#proof[
  This is the semidiscrete finite element approximation theorem of Hill and Süli
  @HillSuli2000, Theorem 4.5, with the $L^2$ projection as the initial value.
  The pressure approximation condition is unnecessary when $dot(bold(X))_h subset dot(bold(X))$,
  as explained in their spatial discretization framework.
  The fixed positive viscosity is absorbed by time and velocity rescaling.
  This is an evolution estimate; it is not inferred solely from pointwise
  elliptic approximation of $bold(v)(t)$.
]

= The graded CN–SAV method <sec-scheme>

== Time mesh and extrapolation

Let $0=t_0<t_1<dots<t_N=T$, $tau_n=t_n-t_(n-1)$, and
$tau=max_(1<=n<=N) tau_n$. Fix
$ alpha in (3/4,1), quad kappa=1/(1-alpha)>4. $ <eq-alpha>
We use meshes satisfying
$
  tau_1=tau_2=delta asymp T(tau/T)^kappa, quad
  tau_n asymp tau(t_(n-1)/T)^alpha quad (n>=3),
$ <eq-grading>
with uniformly bounded adjacent step ratios and
$t_n asymp t_(n-1) asymp t_(n-2)$ for $n>=3$.
Here and below, $a asymp b$ means two-sided inequalities with positive constants
independent of $N$.

For implementation, an explicit mesh with these properties is
$ a_n=1+(n-2)/kappa, quad D_N=1+a_N^kappa, quad delta=T/D_N, $
$
  t_0=0, quad t_1=delta, quad
  t_n=delta(1+a_n^kappa) quad (2<=n<=N).
$ <eq-explicit-grid>
It reaches $T$ exactly and has $tau_1=tau_2=delta$; no terminal step is truncated.
The mean value theorem gives $tau_n=delta xi_n^(kappa-1)$ with
$xi_n in (a_(n-1),a_n)$ for $n>=3$.
The steps are nondecreasing, $1<tau_3/tau_2<e-1$, and
$1<=tau_n/tau_(n-1)<e$ for $n>=4$.
Writing $tau_*=T D_N^(-1/kappa)$ shows
$tau_n asymp tau_*(t_(n-1)/T)^alpha$ and
$tau asymp tau_* asymp T/N$, which proves @eq-grading.
The constants may depend on $kappa$.

For any sequence $q^n$, define
$
  overline(partial)_tau q^n=(q^n-q^(n-1))/tau_n, quad
  overline(q)^n=(q^n+q^(n-1))/2,
$
$
  r_n=tau_n/tau_(n-1), quad overline(t)_n=(t_n+t_(n-1))/2, quad
  tilde(q)^n=(1+r_n/2)q^(n-1)-(r_n/2)q^(n-2) quad (n>=3).
$ <eq-time-notation>
Exact semidiscrete samples retain their time arguments. In particular,
$
  overline(partial)_tau bold(v)_h (t_n)
  =(bold(v)_h (t_n)-bold(v)_h (t_(n-1)))/tau_n, \
  overline(bold(v))_h (t_n)
  =(bold(v)_h (t_n)+bold(v)_h (t_(n-1)))/2, \
  tilde(bold(v))_h (t_n)
  =(1+r_n/2)bold(v)_h (t_(n-1))-(r_n/2)bold(v)_h (t_(n-2)).
$
The same convention defines $overline(S)_h (t_n)$ and
$overline(partial)_tau S_h (t_n)$ from $S_h (t)$.
For use in the implementation and proofs, set
$beta_n=1/exp(-t_n/T)$ for $n=1,2$ and
$beta_n=1/exp(-overline(t)_n/T)$ for $n>=3$.

== Two startup steps and the Crank–Nicolson steps

Initialize $bold(v)_h^0=bb(P)_h bold(v)^0$ and $S_h^0=1$.
The first two steps are backward Euler–SAV steps:
$
  cases(
    overline(partial)_tau bold(v)_h^n+nu A_h bold(v)_h^n+frac(S_h^n, exp(-t_n/T)) B_h (bold(v)_h^(n-1),bold(v)_h^(n-1))=0,
    overline(partial)_tau S_h^n+S_h^n/T=frac(b(bold(v)_h^(n-1),bold(v)_h^(n-1),bold(v)_h^n), exp(-t_n/T)),
  ) quad n=1,2.
$ <eq-startup>
For $n>=3$, use
$
  cases(
    overline(partial)_tau bold(v)_h^n+nu A_h overline(bold(v))_h^n
    +frac(overline(S)_h^n, exp(-overline(t)_n/T)) B_h (tilde(bold(v))_h^n,tilde(bold(v))_h^n)=0,
    overline(partial)_tau S_h^n+overline(S)_h^n/T
    =frac(b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(v))_h^n), exp(-overline(t)_n/T)).
  )
$ <eq-CN>
Both equations are solved together. Because all arguments of $B_h$ are already
known, this is a linear system for $(bold(v)_h^n,S_h^n)$.
For general mixed spaces, every occurrence of $b$ is the same skew form
@eq-trilinear.

#statement([Proposition], title: [Solvability and unconditional joint energy stability])[
  The method has a unique solution for every positive time step and every $h>0$.
  Let $E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$. At the startup steps,
  $
    E^n-E^(n-1)
    +norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2 \
    +2nu tau_n norm(bold(v)_h^n)_1^2+(2tau_n)/T abs(S_h^n)^2=0.
  $ <eq-energy-BE>
  At the Crank–Nicolson steps,
  $
    E^n-E^(n-1)
    +2nu tau_n norm(overline(bold(v))_h^n)_1^2
    +(2tau_n)/T abs(overline(S)_h^n)^2=0.
  $ <eq-energy-CN>
  In particular, $E^n<=E^0$, without a step-ratio or mesh condition.
] <prop-energy>

#proof[
  Test the velocity equation by $2tau_n bold(v)_h^n$ and the scalar equation by
  $2tau_n S_h^n$ at a startup step, and add. The two nonlinear terms cancel.
  The identity $2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2$
  gives @eq-energy-BE. At a Crank–Nicolson step use
  $2tau_n overline(bold(v))_h^n$ and $2tau_n overline(S)_h^n$ instead; then
  $2(a-b,(a+b)/2)=norm(a)^2-norm(b)^2$ gives @eq-energy-CN.

  For uniqueness, subtract two solutions with the same history. If their endpoint
  differences are $(W,Z)$, the same cancellation yields
  $ tau_n^(-1) (norm(W)^2+Z^2)+theta nu norm(W)_1^2+(theta/T) Z^2=0, $
  where $theta=1$ for startup and $theta=1/2$ for Crank–Nicolson.
  Hence $W=0$ and $Z=0$. The finite-dimensional square linear system is therefore
  invertible, which also proves existence.
]

== An implementation with two Stokes solves

The following elimination formula specifies the algorithm without a nonlinear
iteration. In either type of step, let $theta$ have the value used above and set
$
  Q_n=theta bold(v)_h^n+(1-theta)bold(v)_h^(n-1), quad
  Sigma_n=theta S_h^n+(1-theta)S_h^(n-1).
$
Take $Y_n=bold(v)_h^(n-1)$ at startup and $Y_n=tilde(bold(v))_h^n$ afterwards, and put
$G_n=B_h (Y_n,Y_n)$. With
$
  L_n=I+theta tau_n nu A_h, quad
  a=L_n^(-1) bold(v)_h^(n-1), quad d=L_n^(-1) G_n,
$
the scalar and velocity are
$
  Sigma_n=
  (S_h^(n-1)+theta tau_n beta_n (G_n,a)) /
  (1+theta tau_n/T+(theta tau_n beta_n)^2 (G_n,d)), quad
  Q_n=a-theta tau_n beta_n Sigma_n d.
$ <eq-elimination>
Recover $bold(v)_h^n=(Q_n-(1-theta)bold(v)_h^(n-1))/theta$ and
$S_h^n=(Sigma_n-(1-theta)S_h^(n-1))/theta$.
Since $(G_n,L_n^(-1) G_n)>=0$, the denominator is at least
$1+theta tau_n/T>0$.
The two applications of $L_n^(-1)$ are mixed Stokes solves with the same matrix
within a step. The matrix generally changes when $tau_n$ changes.
The expressions involving $G_n$ can be assembled as trilinear forms, without
forming its Riesz representation explicitly.

= Main error and stability results <sec-main>

Define the temporal errors, including the scalar error, by
$
  bold(e)_(bold(v))^n=bold(v)_h (t_n)-bold(v)_h^n, quad e_S^n=S_h (t_n)-S_h^n, \
  cal(E)^n=norm(bold(e)_(bold(v))^n)^2+abs(e_S^n)^2.
$ <eq-error-def>
In particular, $bold(e)_(bold(v))^0=0$ and $e_S^0=0$.

The first theorem applies to the original exactly divergence-free setting.
The initial condition may be any $bold(v)^0 in dot(bold(X))$, so the
class $dot(bold(X)) ∩ L^infinity (Omega)^2$ is included. Its time-step
threshold depends on the fixed data and is independent of $h$.

#statement([Theorem], title: [Uniform temporal error and nodal stability for exactly divergence-free spaces])[
  Assume the spatial hypotheses of @sec-space, exact discrete incompressibility,
  $bold(v)^0 in dot(bold(X))$, and the time-mesh assumptions
  @eq-alpha–@eq-grading with the stated ratio bounds and node comparability.
  There exist constants $tau_0>0$ and $C>0$, depending only on the fixed data
  and the approximation and grading constants, such that, for
  $0<tau<=tau_0$ and every admissible spatial mesh,
  $
    max_(0<=n<=N) norm(bold(v)_h^n)_1<=C, quad
    sum_(n=3)^N tau_n norm(tilde(bold(v))_h^n)_1^2<=C.
  $ <uc-nodal-stability>
  In addition, for $1<=n<=N$,
  $ cal(E)^n<=C tau^4 sigma(t_n)^(4alpha-3), $ <uc-local-error>
  and
  $
    & max_(0<=n<=N) cal(E)^n
      +sum_(n=1)^2 tau_n
      lr((nu norm(bold(e)_(bold(v))^n)_1^2+frac(1, T)abs(e_S^n)^2)) \
    & quad +sum_(n=3)^N tau_n
      lr(
        (nu norm(overline(bold(e))_(bold(v))^n)_1^2
          +frac(1, T)abs(overline(e)_S^n)^2)
      )<=C tau^4.
  $ <uc-global-error>
  Consequently,
  $
    & norm(bold(v) (t_n)-bold(v)_h^n)
      <=C h^2 sigma(t_n)^(-1/2)
      +C tau^2 sigma(t_n)^(2alpha-3/2), \
    & abs(exp(-t_n/T)-S_h^n)
      <=C tau^2 sigma(t_n)^(2alpha-3/2).
  $ <uc-total-error>
  The time differences also satisfy
  $
    max_(1<=n<=N) lr(
      (norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
        +abs(overline(partial)_tau S_h^n))
    )<=C.
  $ <uc-time-stability>
  No relation between $tau$ and $h$ is required.
] <thm-original>

The following additional result supplies stronger discrete norms under
explicit sufficient mesh conditions and also treats general weakly
divergence-free mixed spaces. The condition in the exactly divergence-free
case is additional to @thm-original and is not required for that theorem.
The history-dependent estimates in @thm-history-error and
@prop-history-strong provide further alternative criteria.

#statement([Theorem], title: [Additional strong estimates and the mixed-space extension])[
  Suppose that the assumptions of @sec-space hold, $bold(v)^0 in dot(bold(X))$, and the temporal
  mesh satisfies @eq-alpha–@eq-grading and the stated ratio bounds.
  There exist positive constants $tau_0$, $h_0$, and a sufficiently small
  coupling constant, independent of $h$, $tau$, and $n$, such that the following
  statements hold for $tau<=tau_0$ and $0<h<=h_0<=1$.

  For exactly divergence-free spaces, assume
  $ tau^2<=c_* h, quad dot(bold(X))_h subset dot(bold(X)). $ <eq-coupling-exact>
  For general mixed spaces, fix any $epsilon in (0,1/2]$ and instead assume
  $ tau^2<=c_epsilon h^(1+epsilon). $ <eq-coupling-weak>
  Then
  $
    max_(0<=n<=N) cal(E)^n
    +sum_(n=1)^2 tau_n (nu norm(bold(e)_(bold(v))^n)_1^2+abs(e_S^n)^2/T) \
    +sum_(n=3)^N tau_n (nu norm(overline(bold(e))_(bold(v))^n)_1^2
      +abs(overline(e)_S^n)^2/T)
    <=C tau^4.
  $ <eq-main-temporal>
  For $1<=n<=N$, the total velocity error satisfies
  $
    norm(bold(v) (t_n)-bold(v)_h^n)<=C(tau^2+h^2 sigma(t_n)^(-1/2)), \
    abs(exp(-t_n/T)-S_h^n)<=C tau^2.
  $ <eq-main-total>
  In addition,
  $
    max_(0<=n<=N) (norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
    +max_(1<=n<=N) sigma(t_n)^(1/2) norm(bold(v)_h^n)_(L^infinity)^2<=C,
  $ <eq-main-nodes>
  $
    sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
    +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2 \
    +sum_(n=1)^N tau_n (norm(overline(partial)_tau bold(v)_h^n)^2+abs(overline(partial)_tau S_h^n)^2)<=C.
  $ <eq-main-strong>
] <thm-main>

The constants may grow as $epsilon$ tends to zero; @eq-coupling-weak is a
family of estimates for fixed positive $epsilon$, not its endpoint limit.
The mesh conditions are sufficient for the inverse-estimate proof below.
The unconditional energy identity in @prop-energy and the history-dependent
error estimate in @thm-history-error hold without these conditions.
The maximum-norm estimate uses the displayed initial-time weight. The Stokes
estimate concerns nodal startup values and Crank–Nicolson midpoint averages.

The proof of @thm-original is completed in @sec-resolvent-closure;
the additional estimates are proved in @sec-strong.

= Consistency estimates by the original differentiated-equation argument <sec-consistency>

We retain the consistency quantities $cal(E)_1^n,dots,cal(E)_6^n$ from
Chapter 5 @Original2023. The original proof applies with the nonsmooth time weights once
the differentiated semidiscrete equation is estimated in the discrete dual
norm. Integral Taylor remainders are used only on intervals separated
from zero. The two startup steps are estimated directly in the weak form.

== Original consistency quantities and total defects

For $n=1,2$, define
$
                  cal(E)_1^n & =overline(partial)_tau bold(v)_h (t_n)
                               -partial_t bold(v)_h (t_n), \
  lr((cal(E)_2^n,bold(w)_h)) & =b(bold(v)_h (t_(n-1)),bold(v)_h (t_(n-1)),bold(w)_h) \
                             & quad-b(bold(v)_h (t_n),bold(v)_h (t_n),bold(w)_h), \
                  cal(E)_3^n & =overline(partial)_tau S_h (t_n)-partial_t S_h (t_n), \
                  cal(E)_4^n & =-frac(
                                 b(bold(v)_h (t_(n-1)),bold(v)_h (t_(n-1)),bold(v)_h (t_n)),
                                 exp(-t_n/T)
                               ).
$ <eq-original-startup-defects>
Here and below $bold(w)_h in dot(bold(X))_h$ is arbitrary. The weak
definition of $cal(E)_2^n$ uses the original mixed trilinear form $b$;
it is equivalent to the original projected expression in the exactly
divergence-free case.

For $n>=3$, the original definitions are
$
                  cal(E)_1^n & =overline(partial)_tau bold(v)_h (t_n)
                               -partial_t bold(v)_h (overline(t)_n), \
  lr((cal(E)_2^n,bold(w)_h)) & =b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h) \
                             & quad-b(bold(v)_h (overline(t)_n),bold(v)_h (overline(t)_n),bold(w)_h), \
                  cal(E)_3^n & =overline(partial)_tau S_h (t_n)-partial_t S_h (overline(t)_n), \
                  cal(E)_4^n & =-frac(
                                 b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),
                                   overline(bold(v))_h (t_n)), exp(-overline(t)_n/T)
                               ), \
                  cal(E)_5^n & =A_h bold(v)_h (overline(t)_n)-A_h overline(bold(v))_h (t_n), \
                  cal(E)_6^n & =frac(S_h (overline(t)_n)-overline(S)_h (t_n), T).
$ <eq-original-CN-defects>
The scalar expressions use $b(bold(v)_h (t),bold(v)_h (t),bold(v)_h (t))=0$.
Moreover,
$
  beta_n overline(S)_h (t_n)
  =frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
  =cosh(tau_n/(2T)), quad n>=3.
$ <eq-scalar-factor>

Let $R_(bold(v))^n$ and $R_S^n$ denote the total left-hand defects obtained
by inserting $(bold(v)_h (t_n),S_h (t_n))$ into the numerical equations,
with their scalar coupling moved to the left. On the startup steps,
$
  R_(bold(v))^n=cal(E)_1^n+cal(E)_2^n, quad
  R_S^n=cal(E)_3^n+cal(E)_4^n, quad n=1,2.
$ <eq-total-startup-defects>
On the CN steps, direct substitution of the semidiscrete equation gives
$
  R_(bold(v))^n & =cal(E)_1^n+cal(E)_2^n-nu cal(E)_5^n \
                & quad+lr([cosh(tau_n/(2T))-1])
                  B_h (tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n)), \
          R_S^n & =cal(E)_3^n+cal(E)_4^n-cal(E)_6^n, quad n>=3.
$ <eq-total-CN-defects>
In particular, retaining the original definitions requires the signs
$-nu cal(E)_5^n$ and $-cal(E)_6^n$. The exponential-average defect is
written explicitly; it is part of the total residual and is not a
redefinition of any of $cal(E)_1^n,dots,cal(E)_6^n$.

== Weak time derivatives and integral Taylor remainders

For fixed $h$, the semidiscrete system is a finite-dimensional smooth
equation. Differentiating it twice at $t>0$ and testing with $bold(w)_h$
gives
$
  & lr((partial_(t t t) bold(v)_h (t),bold(w)_h))
    +nu lr((nabla partial_(t t) bold(v)_h (t),nabla bold(w)_h)) \
  & quad+b(partial_(t t) bold(v)_h (t),bold(v)_h (t),bold(w)_h)
    +2b(partial_t bold(v)_h (t),partial_t bold(v)_h (t),bold(w)_h) \
  & quad+b(bold(v)_h (t),partial_(t t) bold(v)_h (t),bold(w)_h)=0.
$ <eq-differentiated-twice>
The $H^1$ trilinear estimate and @lem-smoothing therefore imply
$
  & abs(lr((partial_(t t t) bold(v)_h (t),bold(w)_h))) \
  & quad<=C lr(
      [
        lr((1+norm(bold(v)_h (t))_1))norm(partial_(t t) bold(v)_h (t))_1
        +norm(partial_t bold(v)_h (t))_1^2]
    )norm(bold(w)_h)_1 \
  & quad<=C sigma(t)^(-2)norm(nabla bold(w)_h), quad t>0.
$ <eq-third-derivative-dual>
Thus the third time derivative is used only in the discrete dual norm.
No bound for that derivative at zero is invoked.

For $n>=3$, the exact midpoint derivative remainder is
$
  & overline(partial)_tau bold(v)_h (t_n)
    -partial_t bold(v)_h (overline(t)_n) \
  & quad=frac(1, 2tau_n)integral_(t_(n-1))^(overline(t)_n)
    (s-t_(n-1))^2 partial_(s s s) bold(v)_h (s) dif s \
  & quad quad+frac(1, 2tau_n)integral_(overline(t)_n)^(t_n)
    (t_n-s)^2 partial_(s s s) bold(v)_h (s) dif s.
$ <eq-kernel-derivative-original>
The midpoint-average remainder is
$
  & bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n) \
  & quad=-frac(1, 2)integral_(t_(n-1))^(overline(t)_n)
    (s-t_(n-1))partial_(s s) bold(v)_h (s) dif s \
  & quad quad-frac(1, 2)integral_(overline(t)_n)^(t_n)
    (t_n-s)partial_(s s) bold(v)_h (s) dif s,
$ <eq-kernel-midpoint-original>
and the extrapolation remainder is
$
  & tilde(bold(v))_h (t_n)-bold(v)_h (overline(t)_n) \
  & quad=-frac(tau_n, 2tau_(n-1))integral_(t_(n-2))^(t_(n-1))
    (s-t_(n-2))partial_(s s) bold(v)_h (s) dif s \
  & quad quad-integral_(t_(n-1))^(overline(t)_n)
    (overline(t)_n-s)partial_(s s) bold(v)_h (s) dif s.
$ <eq-kernel-extrapolation-original>
These are vector-valued integral identities. Bounded adjacent step ratios,
node comparability, and @eq-smoothing-high give
$
  & norm(bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n))_1 \
  & quad+norm(tilde(bold(v))_h (t_n)-bold(v)_h (overline(t)_n))_1 \
  & quad quad<=C tau_n^2 sigma(t_(n-2))^(-2), quad n>=3.
$ <eq-interp-error>

== Global, localized and unweighted residual bounds

#statement([Lemma], title: [Residual bounds for nonsmooth data])[
  Set $rho_n^2=norm(R_(bold(v))^n)_(-1,h)^2+abs(R_S^n)^2$.
  Under the spatial and time-grid hypotheses,
  $
    rho_n<=C quad (n=1,2), quad
    rho_n<=C tau_n^2 sigma(t_(n-2))^(-2) quad (n>=3).
  $ <eq-residual-point>
  Consequently,
  $ sum_(j=1)^N tau_j rho_j^2<=C tau^4, $ <eq-residual-sum>
  and the sharper local bound is
  $
    sum_(j=1)^n tau_j rho_j^2
    <=C tau^4 sigma(t_n)^(4alpha-3), quad 1<=n<=N.
  $ <eq-residual-local-sum>
  The unweighted sum also satisfies
  $ sum_(j=3)^N rho_j<=C. $ <eq-residual-unweighted-sum>
  All constants are independent of $h$, $tau$ and $N$.
] <lem-residual>

#proof[
  *Startup.* The semidiscrete weak equation and its uniform $H^1$ bound give
  $
    abs(lr((partial_t bold(v)_h (s),bold(w)_h))) & <=lr((nu norm(bold(v)_h (s))_1+C norm(bold(v)_h (s))_1^2))
                                                   norm(bold(w)_h)_1 \
                                                 & <=C norm(nabla bold(w)_h).
  $ <eq-startup-weak-time>
  For $n=1,2$, the fundamental theorem of calculus therefore yields
  $
    & abs(lr((cal(E)_1^n,bold(w)_h))) \
    & quad<=frac(1, tau_n)integral_(t_(n-1))^(t_n)
      abs(lr((partial_s bold(v)_h (s),bold(w)_h))) dif s
      +abs(lr((partial_t bold(v)_h (t_n),bold(w)_h))) \
    & quad<=C norm(nabla bold(w)_h).
  $ <eq-startup-E1>
  This uses no initial derivative bound. The two convection terms defining
  $cal(E)_2^n$ are each bounded by $C norm(nabla bold(w)_h)$, and the three
  velocity factors in $cal(E)_4^n$ are uniformly bounded in $H^1$.
  Since $S_h (t)=exp(-t/T)$ is smooth,
  $
    norm(cal(E)_1^n)_(-1,h)+norm(cal(E)_2^n)_(-1,h)
    +abs(cal(E)_4^n)<=C, quad abs(cal(E)_3^n)<=C tau_n,
    quad n=1,2.
  $
  This proves the first part of @eq-residual-point.

  *CN steps.* Combining @eq-third-derivative-dual with
  @eq-kernel-derivative-original gives
  $
    abs(lr((cal(E)_1^n,bold(w)_h)))
    <=C tau_n^2 sigma(t_(n-1))^(-2)norm(nabla bold(w)_h).
  $
  For $cal(E)_5^n$, the definition of $A_h$ gives
  $
    abs(lr((cal(E)_5^n,bold(w)_h)))
    <=norm(bold(v)_h (overline(t)_n)-overline(bold(v))_h (t_n))_1
    norm(nabla bold(w)_h).
  $
  For $cal(E)_2^n$, expand the difference of its two convection terms
  by bilinearity. The two undifferenced velocity arguments are uniformly
  bounded in $H^1$, so
  $
    abs(lr((cal(E)_2^n,bold(w)_h)))
    <=C norm(tilde(bold(v))_h (t_n)-bold(v)_h (overline(t)_n))_1
    norm(nabla bold(w)_h).
  $
  The scalar term is estimated by adding and subtracting the intermediate
  third argument $bold(v)_h (overline(t)_n)$ and using
  $b(tilde(bold(v))_h (t_n),bold(v)_h (overline(t)_n),bold(v)_h (overline(t)_n))=0$.
  This gives
  $
    abs(cal(E)_4^n) & <=C norm(tilde(bold(v))_h (t_n)-bold(v)_h (overline(t)_n))_1 \
                    & quad+C norm(overline(bold(v))_h (t_n)-bold(v)_h (overline(t)_n))_1.
  $
  Equation @eq-interp-error bounds all these terms by the asserted
  $tau_n^2 sigma(t_(n-2))^(-2)$, with the test gradient where appropriate.
  The exact scalar supplies
  $ abs(cal(E)_3^n)+abs(cal(E)_6^n)<=C tau_n^2. $
  Finally, the explicit extra term in @eq-total-CN-defects satisfies
  $
    & abs(
        lr([cosh(tau_n/(2T))-1])
        b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h)
      ) \
    & quad<=C tau_n^2 norm(nabla bold(w)_h).
  $
  This completes the pointwise residual estimate.

  *Time-weighted square sums.* The two startup terms contribute at most
  $C delta$. For $n>=3$, @eq-grading and node comparability imply
  $
    sum_(j=3)^n tau_j^5 sigma(t_(j-2))^(-4) & <=C tau^4 sum_(j=3)^n tau_j sigma(t_(j-1))^(4alpha-4) \
                                            & <=C tau^4 integral_0^(t_n) sigma(s)^(4alpha-4) dif s \
                                            & <=C tau^4 sigma(t_n)^(4alpha-3).
  $ <eq-residual-integral>
  The sum–integral comparison includes the fixed node-comparability
  constant. The last integral is finite because $alpha>3/4$; for $t_n>=1$
  the bound follows with a constant depending on the fixed final time.
  Also, the startup scale in @eq-grading gives
  $
    delta asymp tau^4 delta^(4alpha-3)
    <=C tau^4 sigma(t_n)^(4alpha-3), quad n>=1.
  $
  Here $delta<=tau<=1$ may be assumed, and the relation follows from
  $kappa(1-alpha)=1$. Adding the startup contribution proves
  @eq-residual-local-sum, including $n=1,2$. Taking $n=N$ proves
  @eq-residual-sum.

  *Unweighted sum.* Use one power of the grading relation rather than
  squaring a pointwise maximum:
  $
    sum_(j=3)^N rho_j & <=C sum_(j=3)^N tau_j^2 sigma(t_(j-2))^(-2) \
                      & <=C tau sum_(j=3)^N tau_j sigma(t_(j-1))^(alpha-2) \
                      & <=C tau integral_(t_2)^T sigma(s)^(alpha-2) dif s \
                      & <=C tau lr((1+delta^(alpha-1)))<=C.
  $ <eq-residual-unweighted-integral>
  For an empty sum the assertion is immediate. Otherwise $t_2=2delta$,
  and the last inequality follows from
  $delta^(1-alpha) asymp tau$, with the fixed powers of $T$ included in
  the constants. This proves @eq-residual-unweighted-sum.
]

Compared with the original smooth-data consistency lemma, the CN
time weight is $sigma(t)^(-2)$ in place of $sigma(t)^(-3/2)$.
The original grading exponent $alpha>3/4$ controls the resulting square
sum. The localized square sum and the unweighted sum will also be used
in the stability argument.



#block(breakable: false)[
  = The joint velocity–scalar error estimate <sec-error>

  == Error identity and cancellation

  To treat both step types together, use the following notation:

  #figure(
    table(
      columns: (1fr, 1fr, 1.3fr),
      align: center + horizon,
      inset: (x: 5pt, y: 5pt),
      stroke: none,
      table.hline(stroke: 0.6pt),
      table.header([Quantity], [Startup, $n=1,2$], [Crank–Nicolson, $n>=3$]),
      table.hline(stroke: 0.4pt),
      [$X_n$], [$bold(v)_h (t_(n-1))$], [$tilde(bold(v))_h (t_n)$],
      [$Y_n$], [$bold(v)_h^(n-1)$], [$tilde(bold(v))_h^n$],
      [$q_n$, $Q_n$], [$bold(v)_h (t_n)$, $bold(v)_h^n$], [$overline(bold(v))_h (t_n)$, $overline(bold(v))_h^n$],
      [$zeta_n$, $Sigma_n$], [$S_h (t_n)$, $S_h^n$], [$overline(S)_h (t_n)$, $overline(S)_h^n$],
      [$bold(e)_(bold(v))^(n,*)$, $e_S^(n,*)$],
      [$bold(e)_(bold(v))^n$, $e_S^n$],
      [$overline(bold(e))_(bold(v))^n$, $overline(e)_S^n$],
      table.hline(stroke: 0.6pt),
    ),
    caption: [Unified notation for the two types of steps.],
    kind: table,
    placement: none,
  ) <tab-error-notation>
]

Thus $bold(e)_(bold(v))^(n,*)=q_n-Q_n$ and
$e_S^(n,*)=zeta_n-Sigma_n$.
Set
$
  d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n).
$ <eq-nonlinear-difference>
Subtracting the numerical equations from the exact residual equations gives
$
  & overline(partial)_tau bold(e)_(bold(v))^n+nu A_h bold(e)_(bold(v))^(n,*) \
  & quad =R_(bold(v))^n-beta_n zeta_n D_n-beta_n e_S^(n,*) B_h (Y_n,Y_n),
$ <eq-error-velocity>
$
  & overline(partial)_tau e_S^n+frac(1, T) e_S^(n,*) \
  & quad =R_S^n+beta_n lr(⟨D_n,q_n⟩)
    +beta_n lr(⟨B_h (Y_n,Y_n),bold(e)_(bold(v))^(n,*)⟩).
$ <eq-error-scalar>
The decomposition in the velocity equation deliberately retains the exact
scalar $zeta_n$ in front of $D_n$.

Let $J_n=norm(bold(e)_(bold(v))^n-bold(e)_(bold(v))^(n-1))^2+abs(e_S^n-e_S^(n-1))^2$ at startup and
$J_n=0$ afterwards. Testing @eq-error-velocity by $2tau_n bold(e)_(bold(v))^(n,*)$ and
@eq-error-scalar by $2tau_n e_S^(n,*)$ yields
$
  & cal(E)^n-cal(E)^(n-1)+J_n \
  & quad +2nu tau_n norm(bold(e)_(bold(v))^(n,*))_1^2
    +frac(2tau_n, T) abs(e_S^(n,*))^2 \
  & quad =2tau_n lr((lr(⟨R_(bold(v))^n,bold(e)_(bold(v))^(n,*)⟩)+R_S^n e_S^(n,*))) \
  & quad quad -2tau_n beta_n zeta_n lr(⟨D_n,bold(e)_(bold(v))^(n,*)⟩)
    +2tau_n beta_n e_S^(n,*) lr(⟨D_n,q_n⟩).
$ <eq-joint-identity>
The terms containing $e_S^(n,*) B_h (Y_n,Y_n)$ cancel exactly.
Since $norm(q_n)_1<=C$, $abs(zeta_n)<=1$, and $beta_n<=exp(1)$,
Young's inequality, with the positive scalar damping $1/T$, gives
$
  & cal(E)^n-cal(E)^(n-1)+J_n
    +nu tau_n norm(bold(e)_(bold(v))^(n,*))_1^2+frac(tau_n, T) abs(e_S^(n,*))^2 \
  & quad <=C tau_n lr((rho_n^2+norm(D_n)_(-1,h)^2)).
$ <eq-joint-inequality>
The constant depends on fixed $nu$ and $T$, but not on the numerical
velocity. This identity is the reason to estimate the two errors jointly.

== The two startup errors

At the first step $d_1=0$ and $D_1=0$. Hence
$ cal(E)^1+delta nu norm(bold(e)_(bold(v))^1)_1^2+frac(delta, T) abs(e_S^1)^2<=C delta. $
It follows both that $cal(E)^1<=C delta$ and that $norm(bold(e)_(bold(v))^1)_1<=C$.
Consequently $norm(bold(v)_h^1)_1<=C$.
At the second step,
$ D_2=B_h (bold(e)_(bold(v))^1,bold(v)_h (t_1))+B_h (bold(v)_h^1,bold(e)_(bold(v))^1), $
so @eq-B111 gives $norm(D_2)_(-1,h)<=C$ without an inverse estimate.
Summing @eq-joint-inequality for the first two steps therefore yields
$
  cal(E)^1+cal(E)^2
  +sum_(n=1)^2 tau_n (nu norm(bold(e)_(bold(v))^n)_1^2+frac(1, T) abs(e_S^n)^2)
  <=C delta<=C tau^4.
$ <eq-startup-errors>
The individual $L^2$ error is controlled here by $C delta^(1/2)$.
An $O(delta)$ error bound is neither used nor needed.

== The nonlinear estimate in the original Chapter 5 notation <sec-original-nonlinear>

The original spatial hypothesis $nabla dot bold(X)_h subset Q_h$ implies
that every member of $dot(bold(X))_h$ is exactly divergence-free: take
$q_h=nabla dot bold(w)_h$ in the defining constraint. In this setting the
nonlinear estimate can be completed within the original error calculation.
For $n>=3$, retain the original nonlinear differences, expressed through $b$:
$
  & lr((cal(F)_1^n,bold(w)_h)) \
  & quad=-frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
    b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h) \
  & quad quad+frac(overline(S)_h^n, exp(-overline(t)_n/T))
    b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,bold(w)_h),
$ <orig-F1>
$
  & cal(F)_2^n \
  & quad=frac(b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),overline(bold(v))_h (t_n)), exp(-overline(t)_n/T)) \
  & quad quad-frac(b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(v))_h^n), exp(-overline(t)_n/T)).
$ <orig-F2>
Here $bold(w)_h in dot(bold(X))_h$ is arbitrary. Substituting
$overline(S)_h^n=overline(S)_h (t_n)-overline(e)_S^n$ and
$overline(bold(v))_h^n=overline(bold(v))_h (t_n)-overline(bold(e))_(bold(v))^n$
gives the exact cancellation identity
$
  & lr((cal(F)_1^n,overline(bold(e))_(bold(v))^n))
    +overline(e)_S^n cal(F)_2^n \
  & quad=-frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
    b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),overline(bold(e))_(bold(v))^n) \
  & quad quad+frac(overline(S)_h (t_n), exp(-overline(t)_n/T))
    b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(e))_(bold(v))^n) \
  & quad quad+frac(overline(e)_S^n, exp(-overline(t)_n/T))
    b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),overline(bold(v))_h (t_n)) \
  & quad quad-frac(overline(e)_S^n, exp(-overline(t)_n/T))
    b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(v))_h (t_n)).
$ <orig-SAV-cancellation>
In particular, the two terms containing
$overline(e)_S^n b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(e))_(bold(v))^n)$
cancel; no estimate of either term separately is required.

Expand each remaining convection difference about the exact extrapolate:
$
  & b(tilde(bold(v))_h (t_n),tilde(bold(v))_h (t_n),bold(w)_h) \
  & quad-b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,bold(w)_h) \
  & quad=b(tilde(bold(e))_(bold(v))^n,tilde(bold(v))_h (t_n),bold(w)_h) \
  & quad quad+b(tilde(bold(v))_h (t_n),tilde(bold(e))_(bold(v))^n,bold(w)_h) \
  & quad quad-b(tilde(bold(e))_(bold(v))^n,tilde(bold(e))_(bold(v))^n,bold(w)_h).
$ <orig-convection-split>
Exact incompressibility moves the derivative onto the test function.
The semidiscrete smoothing and interpolation estimates therefore give
$
  & abs(b(tilde(bold(e))_(bold(v))^n,tilde(bold(v))_h (t_n),bold(w)_h)) \
  & quad+abs(b(tilde(bold(v))_h (t_n),tilde(bold(e))_(bold(v))^n,bold(w)_h)) \
  & quad<=C norm(tilde(bold(v))_h (t_n))_(L^infinity)
    norm(tilde(bold(e))_(bold(v))^n)norm(nabla bold(w)_h) \
  & quad<=C sigma(t_(n-2))^(-1/4)
    norm(tilde(bold(e))_(bold(v))^n)norm(nabla bold(w)_h).
$ <orig-linear-b>
For the purely quadratic error, the two-dimensional Ladyzhenskaya inequality yields
$
  & abs(b(tilde(bold(e))_(bold(v))^n,tilde(bold(e))_(bold(v))^n,bold(w)_h)) \
  & quad<=norm(tilde(bold(e))_(bold(v))^n)_(L^4)^2 norm(nabla bold(w)_h) \
  & quad<=C norm(tilde(bold(e))_(bold(v))^n)
    norm(nabla tilde(bold(e))_(bold(v))^n)norm(nabla bold(w)_h).
$ <orig-quadratic-b>
Since the exact extrapolate has bounded $H^1$ norm,
$
  norm(nabla tilde(bold(e))_(bold(v))^n)
  <=C+norm(nabla tilde(bold(v))_h^n).
$ <orig-error-gradient>
No inverse inequality is used here.

Apply these bounds to @orig-SAV-cancellation with its two displayed test
functions. The exact stage $overline(bold(v))_h (t_n)$ has bounded $H^1$
norm, and both exact exponential scalar factors are bounded. Young's inequality
and the bounded step ratios then give
$
  & abs(
      lr((cal(F)_1^n,overline(bold(e))_(bold(v))^n))
      +overline(e)_S^n cal(F)_2^n
    ) \
  & quad<=nu/4 norm(nabla overline(bold(e))_(bold(v))^n)^2
    +frac(1, 4T)abs(overline(e)_S^n)^2 \
  & quad quad+C lr(
      (sigma(t_(n-2))^(-1/2)
        +norm(nabla tilde(bold(v))_h^n)^2)
    ) \
  & quad quad quad times lr(
      (norm(bold(e)_(bold(v))^(n-1))^2
        +norm(bold(e)_(bold(v))^(n-2))^2)
    ).
$ <orig-nonlinear-closure>
The first two terms are absorbed by the joint error dissipation. The exact
coefficient $sigma(t)^(-1/2)$ is integrable. The remaining numerical estimate is
$ sum_(n=3)^N tau_n norm(nabla tilde(bold(v))_h^n)^2<=C. $ <orig-history-target>

@thm-original proves @orig-history-target from the scheme.
Its proof in @sec-resolvent-closure starts with the provisional bound
$max_(0<=j<n)norm(nabla bold(v)_h^j)<=K$, obtains the local error estimate
$
  norm(bold(e)_(bold(v))^n)^2+abs(e_S^n)^2
  <=C_K tau^4 sigma(t_n)^(4alpha-3),
$ <orig-local-error>
and then closes that bound with the Crank–Nicolson resolvent.
This supplies the numerical coefficient needed in @orig-nonlinear-closure
without a relation between $tau$ and $h$. The original testing and Gronwall
argument is thus retained; the local time weight provides the additional
control needed for nonsmooth initial data.



== Closing the numerical H¹ bound with the original error equation <sec-resolvent-closure>

This section retains the joint error identity and the trilinear estimates used
above. The additional observation is that a localized error bound can be
summed without time-step weights after applying the Crank–Nicolson resolvent.
Throughout this section, assume
$dot(bold(X))_h subset dot(bold(X))$.
No inverse inequality is used.



#proof[
  Put
  $ p=4alpha-3 in (0,1), quad mu=p/2=2alpha-3/2 in (0,1/2). $ <uc-exponents>
  All constants denoted by $C$ in the mesh estimates below are independent of
  $h$, $tau$, the node index, and the induction bound introduced later.

  *Step 1: residual bounds and two counting estimates.*
  The localized and unweighted estimates of @lem-residual are
  $
    sum_(n=1)^m tau_n rho_n^2
    <=C tau^4 sigma(t_m)^p, quad 1<=m<=N,
  $ <uc-local-residual>
  $ sum_(n=3)^N rho_n<=C. $ <uc-unweighted-residual>
  In the first estimate the startup scale fits exactly because
  $kappa p=kappa-4$. The constant in the second estimate does not depend
  on the induction bound used below.

  We shall also use the following two counting estimates:
  $
    & tau^2 sum_(n=3)^N sigma(t_(n-2))^(mu-1/4)
      <=C tau integral_0^T sigma(t)^(mu-1/4-alpha) dif t<=C tau, \
    & tau^2 sum_(n=3)^N sigma(t_(n-2))^mu
      <=C tau integral_0^T sigma(t)^(mu-alpha) dif t<=C tau.
  $ <uc-counting-estimates>
  To obtain the first inequalities, insert $tau_n/tau_n$ into each summand,
  use the lower bound $tau_n>=c tau sigma(t_(n-1))^alpha$, and compare the
  resulting weighted sum with the integral. The powers in these integrals are
  $mu-1/4-alpha=alpha-7/4>-1$ and
  $mu-alpha=alpha-3/2>-1$. Thus the original condition $alpha>3/4$ suffices.

  *Step 2: startup bounds independent of the spatial mesh.*
  At the first step, $D_1=0$, so @eq-joint-inequality gives
  $ cal(E)^1+delta nu norm(bold(e)_(bold(v))^1)_1^2<=C delta. $
  It follows that $norm(bold(e)_(bold(v))^1)_1<=C$ and hence
  $norm(bold(v)_h^1)_1<=C$.
  At the second step, the already bounded exact and numerical first-step
  velocities imply $norm(D_2)_(-1,h)<=C$ by @eq-B111. A second application
  of @eq-joint-inequality therefore gives
  $ cal(E)^2+delta nu norm(bold(e)_(bold(v))^2)_1^2<=C delta. $
  Together with the initial projection estimate, these inequalities yield
  constants $C_("init")$ and $C_("start")$, depending only on the fixed data,
  such that
  $
    max_(0<=j<=2) norm(bold(v)_h^j)_1<=C_("init"), quad
    norm(bold(e)_(bold(v))^2)_1<=C_("start").
  $ <uc-startup-H1>

  *Step 3: a provisional localized error estimate from past nodal bounds.*
  Fix $K>=C_("init")$. Suppose, for some $m>=3$, that
  $ norm(bold(v)_h^j)_1<=K, quad 0<=j<=m-1. $ <uc-induction-hypothesis>
  Every extrapolate $Y_n=tilde(bold(v))_h^n$ with $3<=n<=m$ is then bounded
  in $H^1$ by $C_r K$. With $X_n=tilde(bold(v))_h (t_n)$ and
  $d_n=X_n-Y_n$, use the bilinear decomposition @orig-convection-split:
  $ D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n). $
  The sharp linear estimate @eq-B-linear, semidiscrete smoothing, and exact
  incompressibility give
  $
    norm(D_n)_(-1,h)
    <=C lr((sigma(t_(n-2))^(-1/4)+1+K))norm(d_n).
  $ <uc-D-provisional>
  In detail, the linear terms have coefficient
  $C norm(X_n)_1^(1/2)norm(A_h X_n)^(1/2)
  <=C sigma(t_(n-2))^(-1/4)$, while
  $norm(B_h (d_n,d_n))_(-1,h)
  <=C norm(d_n)norm(d_n)_1$
  and $norm(d_n)_1<=C+C_r K$.
  The extrapolation coefficients therefore imply
  $
    norm(D_n)_(-1,h)^2
    <=C lr((sigma(t_(n-2))^(-1/2)+(1+K)^2))
    lr((cal(E)^(n-1)+cal(E)^(n-2))).
  $ <uc-D-square>

  Insert this estimate into @eq-joint-inequality. The coefficients multiply
  only errors at earlier nodes. Their weighted sum is bounded by
  $
    C sum_(n=3)^m tau_n
    lr((sigma(t_(n-2))^(-1/2)+(1+K)^2))<=C+C_K T.
  $
  For $F_j=max_(0<=i<=j) cal(E)^i$, dropping the dissipation gives
  $
    F_j<=(1+C tau_j lr((sigma(t_(j-2))^(-1/2)+(1+K)^2))) F_(j-1)
    +C tau_j rho_j^2, quad 3<=j<=m.
  $
  Iteration, $1+x<=exp(x)$, and @uc-local-residual, applied separately
  at each final node $j<=m$, give
  $ cal(E)^j<=C_K tau^4 sigma(t_j)^p, quad 1<=j<=m. $ <uc-provisional-local-error>
  The notation $C_K$ denotes a constant that may depend on the fixed number
  $K$, but is independent of $h$, $tau$, and $m$.
  This estimate includes the new scalar error $e_S^m$: its derivation uses
  the past velocity bounds @uc-induction-hypothesis and does not use an
  $H^1$ bound on $bold(v)_h^m$.
  Taking square roots and using node comparability, we obtain, for
  $3<=n<=m$,
  $
    norm(d_n)+abs(overline(e)_S^n)
    <=C_K tau^2 sigma(t_(n-2))^mu.
  $ <uc-small-errors>

  *Step 4: the Crank–Nicolson resolvent in the $H^1$ norm.*
  Define
  $
    cal(R)_n=lr((I+frac(nu tau_n, 2)A_h))^(-1), quad
    cal(C)_n=cal(R)_n lr((I-frac(nu tau_n, 2)A_h)).
  $ <uc-resolvents>
  Since $A_h$ is positive and self-adjoint,
  its spectral representation gives
  $
    norm(cal(C)_n bold(z)_h)_1<=norm(bold(z)_h)_1, quad
    tau_n norm(cal(R)_n bold(f)_h)_1
    <=frac(2, nu) norm(bold(f)_h)_(-1,h).
  $ <uc-resolvent-bounds>
  Indeed, the two scalar multipliers are bounded by
  $
    abs((1-nu tau_n lambda/2)/(1+nu tau_n lambda/2))<=1, quad
    (tau_n lambda)/(1+nu tau_n lambda/2)<=2/nu, quad lambda>0.
  $
  These estimates do not assert positive-time smoothing of the nodal
  Crank–Nicolson solution.

  For $n>=3$, write the velocity error equation as
  $
    bold(e)_(bold(v))^n=cal(C)_n bold(e)_(bold(v))^(n-1)
    +tau_n cal(R)_n bold(f)_h^n,
  $
  where
  $
    bold(f)_h^n=R_(bold(v))^n-beta_n overline(S)_h (t_n)D_n
    -beta_n overline(e)_S^n B_h (Y_n,Y_n).
  $ <uc-velocity-load>
  All terms are interpreted as their finite-dimensional Riesz representatives.
  Under @uc-induction-hypothesis, @eq-B111 gives
  $norm(B_h (Y_n,Y_n))_(-1,h)<=C_K$.
  Consequently, @uc-D-provisional and @uc-small-errors imply
  $
    & norm(bold(f)_h^n)_(-1,h) \
    & quad <=rho_n+C_K tau^2
      lr((sigma(t_(n-2))^(mu-1/4)+sigma(t_(n-2))^mu)).
  $ <uc-load-bound>
  The possible occurrence of the new scalar error in this load is already
  controlled by @uc-provisional-local-error.
  Iterating @uc-resolvent-bounds, then applying @uc-unweighted-residual and
  @uc-counting-estimates, yields
  $
    & norm(bold(e)_(bold(v))^m)_1
      <=norm(bold(e)_(bold(v))^2)_1
      +frac(2, nu) sum_(n=3)^m norm(bold(f)_h^n)_(-1,h) \
    & quad <=C_("start")+C_("res")+C_K tau.
  $ <uc-H1-closure-bound>
  Here $C_("res")$ is the bound for
  $(2/nu)sum_(n=3)^N rho_n$ in @uc-unweighted-residual and is independent
  of $K$.

  *Step 5: choose the induction bound before the time step.*
  Let $M_*$ be a fixed bound for
  $sup_(0<=t<=T) norm(bold(v)_h (t))_1$ from @lem-smoothing. Choose
  $ K=2 lr((1+C_("init")+M_*+C_("start")+C_("res"))). $ <uc-K-choice>
  This choice depends only on the data. Once $K$ is fixed, choose
  $tau_0<=min(1, T)$ sufficiently small that the final constant in
  @uc-H1-closure-bound satisfies $C_K tau_0<=1$.
  It follows that
  $
    norm(bold(v)_h^m)_1
    <=M_*+norm(bold(e)_(bold(v))^m)_1
    <=M_*+C_("start")+C_("res")+1<K.
  $
  Thus the provisional assumption improves strictly at the new node.
  The startup bounds initiate the induction, proving
  $max_n norm(bold(v)_h^n)_1<=K$.
  The bounded extrapolation coefficients then give
  $
    Lambda_h=sum_(n=3)^N tau_n norm(tilde(bold(v))_h^n)_1^2
    <=C_r T K^2.
  $
  This proves @uc-nodal-stability and makes the constant in
  @uc-provisional-local-error independent of the discretization parameters,
  which proves @uc-local-error.

  Finally, sum @eq-joint-inequality, use @uc-D-square,
  @uc-local-error, and @eq-residual-sum, and include the startup estimates.
  The result is @uc-global-error. Alternatively, it follows directly from
  @thm-history-error and the bound on $Lambda_h$ just proved.
  The spatial error estimate @eq-spatial-error and the identity
  $S_h (t)=exp(-t/T)$ give @uc-total-error.
]

The induction proves the nodal $H^1$ bound and hence the required
extrapolated history bound directly from the scheme. It relies on the
localized error and the resolvent inequality; positive-time nodal
Stokes-operator smoothing is not part of the argument.


== Time differences following from the nodal energy bound <sec-original-time-stability>

The uniform nodal $H^1$ bound also controls the velocity time difference
in the discrete dual norm and the scalar time difference. At a
Crank–Nicolson step, @eq-CN, the definition of the discrete dual norm, and
@eq-B111 give
$
  & norm(overline(partial)_tau bold(v)_h^n)_(-1,h) \
  & quad<=nu norm(nabla overline(bold(v))_h^n)
    +C abs(overline(S)_h^n)norm(nabla tilde(bold(v))_h^n)^2 \
  & quad<=C,
$ <orig-velocity-dual-time>
where the bounded factor $exp(overline(t)_n/T)$ is included in $C$.
The scalar equation similarly gives
$
  & abs(overline(partial)_tau S_h^n) \
  & quad<=frac(1, T)abs(overline(S)_h^n)
    +C norm(nabla tilde(bold(v))_h^n)^2
    norm(nabla overline(bold(v))_h^n) \
  & quad<=C.
$ <orig-scalar-time>
Here the endpoint averages and extrapolates have bounded $H^1$ norms
by the established nodal estimate and the ratio bound; the scalar
averages are bounded by @prop-energy.
At the two startup steps, @eq-startup gives the same estimates with
$bold(v)_h^n$, $S_h^n$, and $bold(v)_h^(n-1)$ in place of the midpoint
velocity, midpoint scalar, and extrapolated velocity, respectively.
Thus
$
  & max_(1<=n<=N)
    lr(
      (norm(overline(partial)_tau bold(v)_h^n)_(-1,h)^2
        +abs(overline(partial)_tau S_h^n)^2)
    ) \
  & quad+sum_(n=1)^N tau_n
    lr(
      (norm(overline(partial)_tau bold(v)_h^n)_(-1,h)^2
        +abs(overline(partial)_tau S_h^n)^2)
    ) \
  & quad<=C,
$ <orig-weak-time-bound>
with a constant independent of $h$ and $tau$; the fixed factor $T$ from
the sum is absorbed into $C$.



== Error bounds in terms of the numerical history <sec-history-error>

The nonlinear difference can also be estimated without an inverse inequality.
This gives an error bound in terms of an explicit measure of the numerical
history. Throughout this subsection, $X_n=tilde(bold(v))_h (t_n)$ and
$Y_n=tilde(bold(v))_h^n$ for $n>=3$, as in @tab-error-notation. Define
$
  M(bold(w)_h)=norm(bold(w)_h)_(L^infinity)+norm(nabla bold(w)_h)_(L^4),
  quad bold(w)_h in dot(bold(X))_h.
$ <hist-M>
$
  Lambda_h=sum_(n=3)^N tau_n norm(Y_n)_1^2, quad
  Gamma_h=sum_(n=3)^N tau_n M(Y_n)^2.
$ <hist-history>
All these quantities are finite on a fixed finite element mesh. A bound
uniform in the discretization parameters is an additional property to be
proved or checked; its role in the error estimate is made explicit below.

#statement([Theorem], title: [Error estimate controlled by the numerical history])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$, the initialization
  in @sec-scheme, and the mesh assumptions @eq-alpha–@eq-grading with the
  stated ratio bounds. Let $0<tau<=tau_0$, where
  $tau_0<=min(1, T)$ is fixed. Either of the following choices is admissible:
  $
    R_h=cases(
      Lambda_h & "when " dot(bold(X))_h subset dot(bold(X)),
      Gamma_h & "for any of the stated conforming mixed spaces".
    )
  $ <hist-R>
  With the unified error notation of @tab-error-notation, let
  $
    cal(D)_N=sum_(n=1)^N tau_n
    (nu norm(bold(e)_(bold(v))^(n,*))_1^2+frac(1, T) abs(e_S^(n,*))^2).
  $ <hist-error-dissipation>
  There are constants $C_0,C_1>0$, independent of $h$, $tau$, $N$, and the
  numerical history, such that
  $
    max_(0<=n<=N) cal(E)^n+cal(D)_N
    <=C_0 exp(C_1 R_h)tau^4.
  $ <hist-error-bound>
  Consequently, for $1<=n<=N$,
  $
    & norm(bold(v)(t_n)-bold(v)_h^n)
      <=C_0 h^2 sigma(t_n)^(-1/2)+C_0 exp(C_1 R_h)tau^2, \
    & abs(exp(-t_n/T)-S_h^n)
      <=C_0 exp(C_1 R_h)tau^2.
  $ <hist-total-error>
  The constants may depend on the fixed data, $nu$, $T$, the domain,
  the spatial approximation constants, the grading constants, and the ratio
  bound. No relation between $tau$ and $h$ is imposed. There is also no
  smallness requirement on an individual history coefficient or on $R_h$.
  In particular, a uniform bound $R_h<=K$ gives a uniform second-order temporal
  error estimate, with a constant depending on $K$.
] <thm-history-error>

#proof[
  Write $d=d_n=X_n-Y_n=tilde(bold(e))_(bold(v))^n$. The semidiscrete estimates
  @eq-smoothing-base and @eq-discrete-GN give
  $
    norm(X_n)_1<=C, quad
    M(X_n)<=C sigma(t_(n-2))^(-1/4).
  $ <hist-background>
  The bounded extrapolation coefficients imply
  $
    norm(d_n)^2<=C_r
    (cal(E)^(n-1)+cal(E)^(n-2)).
  $ <hist-extrapolated-error>

  For $dot(bold(X))_h subset dot(bold(X))$, use
  $ D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n). $ <hist-exact-split>
  The first two terms are bounded by @eq-B-linear. Exact incompressibility,
  integration by parts, and the two-dimensional $L^4$ inequality give
  $
    norm(B_h (d_n,d_n))_(-1,h)
    <=C norm(d_n)_(L^4)^2
    <=C norm(d_n)norm(d_n)_1.
  $ <hist-exact-quadratic>
  Since $norm(d_n)_1^2<=2norm(X_n)_1^2+2norm(Y_n)_1^2$, it follows that
  $
    norm(D_n)_(-1,h)^2
    <=C lr((1+sigma(t_(n-2))^(-1/2)+norm(Y_n)_1^2))
    (cal(E)^(n-1)+cal(E)^(n-2)).
  $ <hist-exact-D>

  For a general mixed space, instead use the exact decomposition
  $ D_n=B_h (d_n,X_n)+B_h (Y_n,d_n). $ <hist-weak-split>
  Write $X=X_n$ and $Y=Y_n$ in the following two identities. The skew form
  and integration by parts yield, for $bold(w)_h in dot(bold(X))_h$,
  $
    b(d,X,bold(w)_h)
    =1/2 (((d dot nabla)X,bold(w)_h)-((d dot nabla)bold(w)_h,X)),
  $ <hist-skew-first>
  $
    b(Y,d,bold(w)_h)
    =-((Y dot nabla)bold(w)_h,d)-1/2((nabla dot Y)d,bold(w)_h).
  $ <hist-skew-second>
  Hölder's inequality and $norm(bold(w)_h)_(L^4)<=C norm(bold(w)_h)_1$ therefore give
  $
    norm(B_h (d,X))_(-1,h)<=C M(X)norm(d), quad
    norm(B_h (Y,d))_(-1,h)<=C M(Y)norm(d).
  $ <hist-weak-linear>
  Combining this with @hist-background and @hist-extrapolated-error proves
  $
    norm(D_n)_(-1,h)^2
    <=C lr((sigma(t_(n-2))^(-1/2)+M(Y_n)^2))
    (cal(E)^(n-1)+cal(E)^(n-2)).
  $ <hist-weak-D>

  To treat both cases together, set
  $
    omega_n=cases(
      norm(Y_n)_1^2 & "for the " Lambda_h " choice",
      M(Y_n)^2 & "for the " Gamma_h " choice"
    ), quad
    a_n=1+sigma(t_(n-2))^(-1/2)+omega_n,
  $ <hist-local-coefficient>
  $ A_m=sum_(n=3)^m tau_n a_n. $ <hist-coefficients>
  Thus @hist-exact-D or @hist-weak-D gives
  $
    norm(D_n)_(-1,h)^2
    <=C a_n (cal(E)^(n-1)+cal(E)^(n-2)).
  $ <hist-D-unified>
  Node comparability and the integrability of $sigma(t)^(-1/2)$ show that
  $
    A_N<=C lr((T+integral_0^T sigma(t)^(-1/2) dif t))+R_h
    <=C+R_h.
  $ <hist-A-bound>

  Inserting @hist-D-unified into @eq-joint-inequality gives
  $
    & cal(E)^n-cal(E)^(n-1)
      +tau_n (nu norm(bold(e)_(bold(v))^(n,*))_1^2+frac(1, T) abs(e_S^(n,*))^2) \
    & quad <=C tau_n rho_n^2
      +C tau_n a_n (cal(E)^(n-1)+cal(E)^(n-2)), quad n>=3.
  $ <hist-error-recurrence>
  Only errors at previous nodes occur on the right. In particular, no factor
  of the form $1-C tau_n a_n$ has to be inverted.
  For $F_m=max_(0<=j<=m) cal(E)^j$, dropping the dissipation gives
  $ F_m<=(1+2C tau_m a_m)F_(m-1)+C tau_m rho_m^2, quad m>=3. $ <hist-F-recurrence>
  Successive substitution, followed by $1+x<=exp(x)$, yields
  $
    F_m<=exp(2C A_m)
    lr((F_2+C sum_(n=3)^m tau_n rho_n^2))
    <=C exp(C R_h)tau^4,
  $ <hist-explicit-Gronwall>
  where @eq-startup-errors and @eq-residual-sum were used in the last step.

  For the cumulative dissipation, sum @hist-error-recurrence from $3$ to $N$,
  use telescoping on the left, and then add the two startup bounds. Dropping
  the nonnegative final error gives
  $
    cal(D)_N
    <=C tau^4+C sum_(n=3)^N tau_n rho_n^2+2C A_N F_N
    <=C(1+A_N)exp(C A_N)tau^4
    <=C exp(C R_h)tau^4.
  $ <hist-dissipation-bound>
  The last step follows from @hist-A-bound and $1+x<=exp(x)$; thus the
  polynomial history factor is absorbed into the exponential without a
  smallness assumption. This proves @hist-error-bound.
  Taking square roots and using @eq-spatial-error proves @hist-total-error,
  after enlarging the fixed constants.
]

The energy identity and the history criterion involve different temporal
combinations. Indeed, the definitions give the exact identity
$
  tilde(bold(v))_h^n-overline(bold(v))_h^n
  =tau_n/2 lr((overline(partial)_tau bold(v)_h^(n-1)-overline(partial)_tau bold(v)_h^n)), quad n>=3.
$ <hist-average-extrapolation>
The energy estimate controls $sum_n tau_n norm(overline(bold(v))_h^n)_1^2$ at the
Crank–Nicolson steps. To infer a bound on the extrapolated history from it,
one must also control the temporal-gradient differences in
@hist-average-extrapolation. @thm-original supplies the required bound on $Lambda_h$ in the
exactly divergence-free setting through the resolvent induction.
For general mixed spaces, a uniform bound on $Gamma_h$ remains an
alternative criterion to the sufficient inverse-estimate condition.
The identity explains why midpoint energy alone is not the estimate
used to close the original divergence-free proof.

#block(breakable: false)[
  #statement([Proposition], title: [Strong stability under a full numerical-history bound])[
    Use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$, and define
    $ hat(Gamma)_h=sum_(n=1)^N tau_n M(Y_n)^2. $ <hist-full-Gamma>
    Under the same spatial and temporal assumptions, the solution satisfies
    $
      & max_(0<=n<=N)(norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
      & quad +sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
        +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2 \
      & quad +sum_(n=1)^N tau_n
        (norm(overline(partial)_tau bold(v)_h^n)^2+abs(overline(partial)_tau S_h^n)^2)
        <=C_0 exp(C_1 hat(Gamma)_h).
    $ <hist-strong-bound>
    Here $C_0,C_1$ are independent of $h$, $tau$, $N$, and the numerical history.
    In particular, a uniform bound on $hat(Gamma)_h$ implies the displayed
    strong stability estimates without a $tau$–$h$ condition.
  ] <prop-history-strong>
]

#proof[
  Let $Q_n,Sigma_n$ be the stage values in @tab-error-notation and set
  $G_n=B_h (Y_n,Y_n)$. The Riesz definition of $B_h$, the skew form, and
  the $L^2$ contraction of $bb(P)_h$ give
  $
    norm(G_n)
    <=C norm(Y_n)_(L^infinity)norm(Y_n)_1
    <=C M(Y_n)norm(Y_n)_1.
  $ <hist-strong-load>
  Put $H_n=norm(bold(v)_h^n)_1^2$, $mu_n=M(Y_n)^2$, and let $J_(1,n)$ equal
  $norm(bold(v)_h^n-bold(v)_h^(n-1))_1^2$ for $n=1,2$ and zero for $n>=3$.
  By @prop-energy, both $abs(Sigma_n)$ and $norm(Q_n)$ are uniformly bounded.
  Testing the velocity equation by $2tau_n A_h Q_n$ and applying Young's
  inequality therefore yields
  $
    H_n-H_(n-1)+J_(1,n)+nu tau_n norm(A_h Q_n)^2
    <=C tau_n norm(G_n)^2
    <=C tau_n mu_n norm(Y_n)_1^2.
  $ <hist-H1-recurrence>
  At startup, $norm(Y_n)_1^2=H_(n-1)$. At a Crank–Nicolson step, the bounded
  extrapolation coefficients give
  $ norm(Y_n)_1^2<=C_r (H_(n-1)+H_(n-2)). $ <hist-extrapolated-H1>
  Consequently, for $Z_m=max_(0<=j<=m)H_j$, @hist-H1-recurrence implies
  $ Z_m<=(1+C tau_m mu_m)Z_(m-1), quad 1<=m<=N, $ <hist-Z-recurrence>
  where the constant incorporates the ratio bound. Iteration gives
  $
    max_(0<=n<=N)norm(bold(v)_h^n)_1^2
    <=H_0 exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h).
  $ <hist-H1-bound>
  The last inequality follows from @eq-Ph-stable and $bold(v)^0 in dot(bold(X))$.
  Again, all coefficients multiply known history values, so no individual
  step-size smallness condition is needed.

  Using @hist-strong-load and @hist-H1-bound, we obtain
  $
    sum_(n=1)^N tau_n norm(G_n)^2
    <=C hat(Gamma)_h exp(C hat(Gamma)_h).
  $ <hist-full-load-sum>
  Summing @hist-H1-recurrence before its final inequality, and dropping
  the nonnegative terminal and jump terms, gives
  $
    sum_(n=1)^N tau_n norm(A_h Q_n)^2
    <=C lr((H_0+sum_(n=1)^N tau_n norm(G_n)^2))
    <=C(1+hat(Gamma)_h)exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h).
  $ <hist-Stokes-sum>
  The last constant in the exponential has been enlarged.

  Finally, the two scheme equations imply
  $
    norm(overline(partial)_tau bold(v)_h^n)^2
    <=C(norm(A_h Q_n)^2+norm(G_n)^2),
  $ <hist-velocity-time>
  $
    abs(overline(partial)_tau S_h^n)^2
    <=C(abs(Sigma_n)^2+norm(G_n)^2 norm(Q_n)^2)
    <=C(1+norm(G_n)^2).
  $ <hist-time-differences>
  Multiply by $tau_n$ and sum. Equations @hist-full-load-sum and
  @hist-Stokes-sum, together with $sum_n tau_n=T$, prove the time-difference
  part of @hist-strong-bound. The scalar nodal bound follows from
  @prop-energy. Since $Q_n=bold(v)_h^n$ at startup and $Q_n=overline(bold(v))_h^n$ afterwards,
  the Stokes sum has exactly the form displayed in the proposition.
]

Including the two startup loads in @hist-full-Gamma is needed for this
proof of the full Stokes and time-difference sums. If only $Gamma_h$ from
@hist-history is bounded, the same argument starts at $n=3$, using the
startup $H^1$ bounds proved above; it gives uniform nodal $H^1$ bounds and
the Stokes and time-difference sums from $n=3$ onward. The proposition
does not supply a nodal weighted $L^infinity$ bound. That additional
conclusion is proved in @sec-strong under the mesh condition of
@thm-main.


== The additional inverse-estimate argument

This argument proves convergence for the general mixed-space extension.
It also gives the same error bound under the additional exact-divergence
mesh condition used in @sec-strong. The principal result @thm-original
has already been proved without that condition.

For $n>=3$, write $X=X_n$ and $d=d_n=tilde(bold(e))_(bold(v))^n$. Bilinearity gives
$ D_n=B_h (d,X)+B_h (X,d)-B_h (d,d). $ <eq-D-split>
The semidiscrete smoothing estimates and bounded extrapolation coefficients
imply
$ norm(X)_1<=C, quad norm(A_h X)<=C sigma(t_(n-2))^(-1/2). $
By @eq-discrete-GN and @eq-B-linear,
$
  norm(B_h (d,X)+B_h (X,d))_(-1,h)
  <=C sigma(t_(n-2))^(-1/4)norm(d).
$ <eq-D-linear>
Only the quadratic term involves two error factors.

To combine the two spatial settings, let
$
  chi=cases(
    1 & "if " dot(bold(X))_h subset dot(bold(X)),
    1+epsilon & "for a fixed " epsilon in (0,1/2] " otherwise"
  ).
$
The corresponding part of @lem-discrete gives
$ norm(B_h (d,d))_(-1,h)<=C_chi h^(-chi)norm(d)^2. $ <eq-D-quadratic>
Suppose inductively that $cal(E)^j<=M tau^4$ for all $j<n$.
The ratio bound then yields
$ norm(d)<=C_r M^(1/2)tau^2. $
Choose the coupling constant so that
$ C_chi C_r M^(1/2)tau^2 h^(-chi)<=1. $ <eq-ball-condition>
Under this condition, @eq-D-linear and @eq-D-quadratic imply
$
  norm(D_n)_(-1,h)^2
  <=C(1+sigma(t_(n-2))^(-1/2))
  (cal(E)^(n-1)+cal(E)^(n-2)).
$ <eq-D-final>
After the smallness condition has been imposed, the constant in this last
estimate is independent of $M$.

== Discrete Gronwall argument and closure of the induction

Put $a_n=1+sigma(t_(n-2))^(-1/2)$ for $n>=3$. Node comparability gives
$ sum_(n=3)^N tau_n a_n<=C lr((T+integral_0^T sigma(t)^(-1/2) dif t))<=C. $ <eq-integrable-coefficient>
Combining @eq-joint-inequality with @eq-D-final, and temporarily dropping
the nonnegative dissipation terms, yields
$
  cal(E)^n<=cal(E)^(n-1)+C tau_n rho_n^2
  +C tau_n a_n (cal(E)^(n-1)+cal(E)^(n-2)).
$
Thus, for $F_n=max_(0<=j<=n) cal(E)^j$,
$ F_n<=(1+C tau_n a_n)F_(n-1)+C tau_n rho_n^2. $
Iterating and using $1+x<=exp(x)$, @eq-startup-errors,
@eq-residual-sum, and @eq-integrable-coefficient gives
$
  F_n<=exp(C sum_(j=3)^n tau_j a_j)
  lr((F_2+C sum_(j=3)^n tau_j rho_j^2))
  <=C_G tau^4.
$ <eq-gronwall-bound>

For a noncircular choice of constants, first calculate $C_G$ using the
fixed unit bound on the quadratic coefficient in @eq-ball-condition.
Choose $M$ larger than twice this constant and the startup constant.
Then choose the coupling constant small enough that @eq-ball-condition holds
for this fixed $M$.
The estimate @eq-gronwall-bound is strictly stronger than the induction
assumption at the new index. The startup estimate supplies the base case,
so the induction reaches $N$.

Finally, sum @eq-joint-inequality and use the proved maximum error bound in
@eq-D-final. The nonlinear sum is at most
$C tau^4 sum_(n=3)^N tau_n a_n<=C tau^4$.
Together with @eq-startup-errors, this proves @eq-main-temporal.
The triangle inequality and @lem-spatial give @eq-main-total.
In particular, the spatial error enters only after the temporal induction;
an inverse inequality is never applied to the total continuous-to-discrete error.

= Strong stability of the numerical solution <sec-strong>

Uniform nodal $H^1$ stability in the original divergence-free setting
is already proved in @thm-original without a time-step–mesh condition.
This section proves the further maximum-norm and strong Stokes estimates
of @thm-main under its additional sufficient mesh conditions.
The criterion in @prop-history-strong gives another route to the
time-summed strong estimates.

== Nodal spatial norms

By @eq-inverse and @eq-main-temporal,
$ norm(bold(e)_(bold(v))^n)_1<=C h^(-1)norm(bold(e)_(bold(v))^n)<=C tau^2/h. $
Both @eq-coupling-exact and @eq-coupling-weak imply $tau^2/h<=C$ for $h<=1$.
The semidiscrete $H^1$ bound therefore yields
$ max_(0<=n<=N)norm(bold(v)_h^n)_1<=C. $ <eq-strong-H1>
The nodal scalar bound is already supplied by @prop-energy.
The two-dimensional maximum-norm inverse estimate and @eq-discrete-GN give,
for $n>=1$,
$
  norm(bold(v)_h^n)_(L^infinity) & <=norm(bold(v)_h (t_n))_(L^infinity)+C h^(-1)norm(bold(e)_(bold(v))^n) \
                                 & <=C sigma(t_n)^(-1/4)+C tau^2/h
                                   <=C sigma(t_n)^(-1/4).
$ <eq-strong-Linfty>
This proves @eq-main-nodes. The time weight cannot be discarded using this
argument, even if the continuous initial velocity also belongs to $L^infinity$.

== Summability of the explicit convective load

Recall $G_n=B_h (Y_n,Y_n)$ from @eq-elimination.
For $n>=3$, put $X=tilde(bold(v))_h (t_n)$ and $d=tilde(bold(e))_(bold(v))^n$, so $Y_n=X-d$.
We have
$
  norm(d)<=C tau^2, quad norm(d)_1<=C tau^2/h, quad
  norm(A_h d)<=C tau^2/h^2,
$
and $norm(X)+norm(X)_1<=C$,
$norm(A_h X)<=C sigma(t_(n-2))^(-1/2)$.
Using @eq-B-L2 with equal arguments first gives
$ norm(B_h (X,X))<=C sigma(t_(n-2))^(-1/4). $
For the cross terms, the same estimate gives
$
  norm(B_h (d,X))+norm(B_h (X,d))
  <=C lr(((norm(d)norm(d)_1)^(1/2)+norm(d)_1))
  sigma(t_(n-2))^(-1/4)
  <=C sigma(t_(n-2))^(-1/4).
$
For the remaining term,
$
  norm(B_h (d,d))
  <=C norm(d)^(1/2)norm(d)_1 norm(A_h d)^(1/2)
  <=C(tau^2/h)^2<=C.
$
Consequently
$ norm(G_n)^2<=C(1+sigma(t_(n-2))^(-1/2)) quad (n>=3). $ <eq-load-CN>

At the two startup steps, @eq-strong-H1 and the inverse inequality imply
$
  norm(G_n)^2
  <=C norm(Y_n)norm(Y_n)_1^2 norm(A_h Y_n)<=C h^(-1), quad n=1,2.
$
The contribution of these two loads is bounded because
$ delta/h<=C tau^4/h=C tau^2 (tau^2/h)<=C. $
Using @eq-integrable-coefficient for the remaining steps, we obtain
$ sum_(n=1)^N tau_n norm(G_n)^2<=C. $ <eq-load-sum>

== Discrete Stokes and time-derivative bounds

Test the velocity equation by $2tau_n A_h Q_n$.
Let $J_(1,n)=norm(bold(v)_h^n-bold(v)_h^(n-1))_1^2$ for $n=1,2$ and
$J_(1,n)=0$ otherwise. The result, followed by Young's inequality, is
$
  & norm(bold(v)_h^n)_1^2-norm(bold(v)_h^(n-1))_1^2+J_(1,n) \
  & quad +nu tau_n norm(A_h Q_n)^2
    <=C tau_n norm(G_n)^2.
$ <eq-test-stokes>
Here $abs(Sigma_n)<=C$ follows from the joint energy bound.
Summing @eq-test-stokes and using @eq-load-sum proves the first two sums
in @eq-main-strong.

The equations themselves now imply
$ norm(overline(partial)_tau bold(v)_h^n)^2<=C(norm(A_h Q_n)^2+norm(G_n)^2), $
$
  abs(overline(partial)_tau S_h^n)^2
  <=C(abs(Sigma_n)^2+norm(G_n)^2 norm(Q_n)^2)
  <=C(1+norm(G_n)^2).
$
Multiply by $tau_n$ and sum to prove the final sum in @eq-main-strong.
This completes the proof of @thm-main.
The Stokes-operator bound for Crank–Nicolson is a bound on $A_h overline(bold(v))_h^n$;
it has not been replaced by a nodal bound on $A_h bold(v)_h^n$.

= Numerical experiments <sec-numerics>

This section specifies reproducible experiments for the unforced problem on
$Omega=(0,1)^2$, with $nu=T=1$. The numerical entries and plot panels are
intentionally empty: the configurations below are proposed tests, and no measured
convergence rates or stability outcomes are asserted.

== Spatial discretization and a nonsmooth initial velocity

The principal study uses the exactly divergence-free Scott–Vogelius
$P_2$–$P_1^"disc"$ pair. Divide the square into $m times m$ cells of width
$ell=1/m$ and split each cell along its southwest–northeast diagonal.
Apply the three-way Alfeld split by joining the barycenter of each original
triangle to its three vertices. For comparison, use the continuous
Taylor–Hood $P_2$–$P_1$ pair on the original triangulation. Both discretizations
have zero velocity boundary values and a mean-zero pressure. The Alfeld split is the barycentric refinement relevant to
@GuzmanNeilan2018, rather than a six-triangle subdivision.
In both cases, record $h=max_(K in cal(T)_h) "diam"(K)$, not $ell$.
For these prescribed affine meshes, $h=sqrt(2)/m$; the Alfeld split retains the
longest original edges. Use the skew form throughout and initialize with the
$L^2$ projection $bold(v)_h^0=bb(P)_h bold(v)^0$, $S_h^0=1$.

Take $beta=7/4$ and define
$
  f(x)=[x(1-x)]^beta, quad psi(x, y)=f(x)f(y), quad
  bold(v)^0 (x,y)=mat(f(x)f'(y); -f'(x)f(y)),
$ <eq-numerical-initial>
where $f'(x)=beta[x(1-x)]^(beta-1)(1-2x)$.
This datum belongs to $dot(bold(X)) ∩ L^infinity (Omega)^2$ but not to $H^2 (Omega)^2$.
Indeed, $f$ and $f'$ are bounded, continuous, and zero at both endpoints.
Near zero, $f''(x)$ has a nonzero leading term proportional to $x^(-1/4)$,
which is square-integrable; the endpoint at one is identical. Thus $f in H^2 (0,1)$
and $bold(v)^0 in H_0^1 (Omega)^2$. The two mixed derivatives of $psi$ cancel in
$nabla dot bold(v)^0$. On the other hand, $f'''(x)$ has a nonzero leading term
proportional to $x^(-5/4)$. Hence
$partial_(x x) v_2^0=-f'''(x)f(y)$ is not square-integrable on a strip with
$1/4<y<3/4$, proving the asserted failure of $H^2$ regularity.

Use the explicit temporal grid specified in @sec-scheme with exponent
$kappa=1/(1-alpha)$. The default is $kappa=5$ ($alpha=4/5$).
Record the actual largest step $tau=max_n tau_n$ for every run.
The planned integers $N$ below count all time steps, including the two Euler–SAV
startup steps. Keep the final-time parameter $T$ in $S_h (t)=exp(-t/T)$ fixed
when constructing references or stopping a run at an intermediate observation time.

== Error definitions and reference validation

For a fixed finite element space, compute a time reference $bold(v)_"ref"$ using the
same spatial matrices, convection form, quadrature, and initial projection.
Subdivide every trial interval into $q$ equal subintervals, beginning with
$q=8$, and successively double $q$. Apply the same two-step startup to each
reference grid. All trial nodes are then reference nodes, so no temporal
interpolation is needed. Define
$
  E_v^T=norm(bold(v)_h^N-bold(v)_"ref" (T)), quad
  E_v^"max"=max_(0<=n<=N) norm(bold(v)_h^n-bold(v)_"ref" (t_n)),
$ <eq-numerical-time-errors>
$
  E_S^"max"=max_(0<=n<=N) abs(e_S^n)
  =max_(0<=n<=N) abs(S_h^n-exp(-t_n/T)).
$ <eq-numerical-scalar-error>
The scalar error uses the exact reference. For successive resolutions, calculate
the observed order from the actual largest steps,
$
  q_E=ln(E_"coarse"/E_"fine") /
  ln(tau_"coarse"/tau_"fine").
$ <eq-numerical-rate>

Validate each velocity reference by at least two successive refinements: both
changes must be at most $5%$ of the smallest nonzero error reported in that study,
in the same norm and at the same comparison times. This is a numerical resolution
check, not an a priori bound on the unknown reference error. Tighten linear-solver
tolerances independently until the reported errors are unchanged at the required
precision.

On affine triangles, a rule exact for degree six suffices for the polynomial
mass, diffusion, convection, and error integrals used here. The fractional-power
initial datum requires a separate quadrature convergence check. Increase the
quadrature order, or subdivide boundary elements for integration, until the
projected initial value and the reported errors are numerically resolved.
Repeat this check after spatial refinement. In temporal comparisons, use the
identical computed initial vector for trial and reference solutions.

== Temporal order, spatial order, and the effect of grading

*Temporal study.* Keep the Scott–Vogelius space fixed at $m=32$, use $kappa=5$, and
take $N=32,64,128,256$. Repeat on $m=64$ and with the Taylor–Hood comparison space. Comparing each run with its reference in the identical spatial space
isolates temporal error from spatial approximation error. Report both the
final-time error and the maximum over all trial nodes.
As an optional amplitude check, repeat selected temporal and energy runs with
$32 bold(v)^0$, recomputing its initial projection and all reference solutions.

#result-table(
  (0.7fr, 0.9fr, 1fr, 1.1fr, 0.75fr, 1.1fr, 0.75fr),
  ([$N$], [$tau$], [$E_v^T$], [$E_v^"max"$], [$q_v$], [$E_S^"max"$], [$q_S$]),
  (
    ([32], blank, blank, blank, blank, blank, blank),
    ([64], blank, blank, blank, blank, blank, blank),
    ([128], blank, blank, blank, blank, blank, blank),
    ([256], blank, blank, blank, blank, blank, blank),
  ),
  [Planned temporal convergence study for Scott–Vogelius, $m=32$, $kappa=5$.
    Orders $q_v,q_S$ refer to the two maximum errors. All measured entries are blank.],
  [],
) <tab-numerical-time>

*Spatial study.* Use $m=8,16,32,64$ and observe at fixed positive times
$t_*=1/4$ and $t_*=1$. For each mesh, refine time until its temporal uncertainty
is negligible relative to the smallest reported spatial error. Start the spatial
reference at $m_"ref"=128$ and refine it further under the same $5%$ validation
criterion. All computations used for a comparison must end a step exactly at
$t_*$. Integrate differences between finite element functions on a common
refinement of their triangulations. Do not replace the fine function by its nodal
interpolant on the coarse mesh. The reference is a resolved numerical solution,
not an exact solution. At the node satisfying $t_n=t_*$, use
$E_x (t_*)=norm(bold(v)_h^n-bold(v)_"ref" (t_*))$ and compute spatial orders
using the actual diameter ratios $h_"coarse"/h_"fine"$.

#result-table(
  (0.7fr, 0.9fr, 1.25fr, 0.8fr, 1.25fr, 0.8fr),
  ([$m$], [$h$], [$E_x (1/4)$], [$q_x (1/4)$], [$E_x (1)$], [$q_x (1)$]),
  (
    ([8], blank, blank, blank, blank, blank),
    ([16], blank, blank, blank, blank, blank),
    ([32], blank, blank, blank, blank, blank),
    ([64], blank, blank, blank, blank, blank),
  ),
  [Planned spatial convergence study at fixed positive times, with $kappa=5$.
    The column $m$ specifies the underlying square cells; $h$ is the triangle diameter.],
  [],
) <tab-numerical-space>

*Grading study.* On the fixed Scott–Vogelius mesh $m=32$, repeat
$N=32,64,128,256$ for $kappa=1,3,5,6$ using independently validated same-space
references. The first choice is a uniform grid. The choices $kappa=1,3$ lie
outside the sufficient grading range $kappa>4$ proved here, and serve as
comparisons. Fit orders against measured $tau$, and inspect maximum-node errors
as well as final-time errors so that the initial layer is not omitted.

#result-table(
  (0.7fr, 0.8fr, 0.95fr, 1.2fr, 1fr, 1.2fr),
  ([$kappa$], [$N$], [$tau$], [$E_v^"max"$], [Fitted $q_v$], [$E_S^"max"$]),
  (
    ([1], [256], blank, blank, blank, blank),
    ([3], [256], blank, blank, blank, blank),
    ([5], [256], blank, blank, blank, blank),
    ([6], [256], blank, blank, blank, blank),
  ),
  [Planned grading comparison. Error columns are reserved for the finest planned
    run; the fitted order uses the full four-level sequence. No results are supplied.],
  [],
) <tab-numerical-grading>

#empty-panel(
  [Reserved log–log panel for maximum-node velocity errors versus measured $tau$
    at $kappa=1,3,5,6$. Curves and reference-slope lines have not been plotted.],
  [],
  height: 29mm,
) <fig-numerical-grading>

== Energy identities and independent space–time refinement

For both finite element families, test the joint energy
$E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$ on $m=16$, with $kappa=1,5$ and
$N=4,8,16,32$. Define the nonnegative step dissipation by
$
  D_n=cases(
    norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2
    +2tau_n norm(bold(v)_h^n)_1^2+2tau_n abs(S_h^n)^2 & quad 1<=n<=2,
    2tau_n norm(overline(bold(v))_h^n)_1^2+2tau_n abs(overline(S)_h^n)^2 & quad n>=3.
  )
$ <eq-numerical-dissipation>
The identities predict $R_n=E^n-E^(n-1)+D_n=0$ in exact arithmetic for every
positive step size. Record
$
  eta_E=max_n abs(R_n)/E^0, quad
  eta_C=abs(E^N+sum_(n=1)^N D_n-E^0)/E^0, quad
  G_+=max_n max(0, E^n-E^(n-1))/E^0.
$ <eq-numerical-energy-check>
Use the same assembled convection in the velocity and scalar equations.
Solver and quadrature refinement should accompany any nonzero balance defect.
These checks concern the joint velocity–scalar energy; they do not require the
kinetic energy alone to decrease at every step.

#result-table(
  (0.85fr, 0.65fr, 0.65fr, 0.9fr, 1fr, 1fr, 1fr),
  ([Pair], [$kappa$], [$N$], [$tau$], [$eta_E$], [$eta_C$], [$G_+$]),
  (
    ([TH], [1], [8], blank, blank, blank, blank),
    ([TH], [5], [8], blank, blank, blank, blank),
    ([SV], [1], [8], blank, blank, blank, blank),
    ([SV], [5], [8], blank, blank, blank, blank),
  ),
  [Blank energy diagnostics for selected planned runs at $m=16$.
    TH and SV denote the two finite element pairs. Repeat at the other stated values of $N$.],
  [],
) <tab-numerical-energy>

For the independent-refinement study, use $kappa=5$, $m=16,32,64$, and
$N=4,8,16,32,64$ for each pair. The principal theorem for Scott–Vogelius
requires sufficiently small $tau$ independent of $h$; it imposes no bound
on $tau^2/h$. To compare with the secondary theorem, also report
$ R_"ex"=tau^2/h, quad R_"wk"=tau^2/h^(1+epsilon), quad epsilon=1/2. $
Small $R_"wk"$ is the sufficient condition for the Taylor–Hood convergence
result with this fixed $epsilon$. Small $R_"ex"$ is used for the additional
strong-norm theorem for Scott–Vogelius, while @thm-original already gives
its temporal error and nodal $H^1$ bound with independent refinement.
The constants defining sufficiently small steps and ratios are not numerical
thresholds specified by these proofs. Compare same-space errors and energy
diagnostics throughout the sweep.

#result-table(
  (0.75fr, 0.65fr, 0.8fr, 1.1fr, 1.1fr, 1.2fr),
  ([Pair], [$m$], [$tau$], [$R_"ex"$], [$R_"wk"$], [$E_v^"max"$]),
  (
    ([TH], [16], blank, blank, blank, blank),
    ([TH], [32], blank, blank, blank, blank),
    ([TH], [64], blank, blank, blank, blank),
    ([SV], [16], blank, blank, blank, blank),
    ([SV], [32], blank, blank, blank, blank),
    ([SV], [64], blank, blank, blank, blank),
  ),
  [Blank independent-refinement diagnostics for the planned $N=8$, $kappa=5$ slice of the sweep.
    All ratios use the actual largest time step and maximum triangle diameter.],
  [],
) <tab-numerical-coupling>

#empty-panel(
  [Reserved panel for $E^n/E^0$ and $(E^n+sum_(j=1)^n D_j)/E^0$ versus $t_n$
    in selected coarse-step runs. No computed energy traces are shown.],
  [],
  height: 29mm,
) <fig-numerical-energy>

== Strong-stability diagnostics

For each finite element family, use $kappa=5$, $m=16,32,64$, and $N=4m$.
This gives $tau asymp h$, so that $R_"ex"=O(h)$ and
$R_"wk"=O(h^(1/2))$ for $epsilon=1/2$. Record the four quantities
$
  M_1=max_(0<=n<=N) norm(bold(v)_h^n)_1^2, quad
  M_infinity=max_(1<=n<=N) sigma(t_n)^(1/2)norm(bold(v)_h^n)_(L^infinity)^2,
$
$
  J_t=sum_(n=1)^N tau_n norm(overline(partial)_tau bold(v)_h^n)^2, quad
  J_A=sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
  +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2.
$
For Scott–Vogelius, @thm-original predicts a uniform $M_1$ independently
of the mesh ratio. The other three diagnostics are covered by the additional
strong estimates once their sufficient conditions hold. Keep the nodal
startup terms and midpoint Crank–Nicolson terms in $J_A$ as written.

Evaluate the velocity maximum norm by elementwise polynomial optimization,
including edge and interior extrema of the Euclidean norm. If an approximate
maximum is obtained by sampling, refine the sampling independently until this
diagnostic is resolved; a vertex maximum alone does not define the finite element
$L^infinity$ norm. Compute $A_h v_h$ through the mass-matrix Riesz problem on
$dot(bold(X))_h$, namely $(A_h v_h,z_h)=(nabla v_h,nabla z_h)$ for every $z_h in dot(bold(X))_h$,
and evaluate its $L^2$ norm with the mass matrix. A mixed implementation must
include the discrete divergence constraint in this solve.

#result-table(
  (0.7fr, 0.6fr, 0.7fr, 0.8fr, 1fr, 1fr, 1fr, 1fr),
  ([Pair], [$m$], [$N$], [$tau$], [$M_1$], [$M_infinity$], [$J_t$], [$J_A$]),
  (
    ([TH], [16], [64], blank, blank, blank, blank, blank),
    ([TH], [32], [128], blank, blank, blank, blank, blank),
    ([TH], [64], [256], blank, blank, blank, blank, blank),
    ([SV], [16], [64], blank, blank, blank, blank, blank),
    ([SV], [32], [128], blank, blank, blank, blank, blank),
    ([SV], [64], [256], blank, blank, blank, blank, blank),
  ),
  [Blank strong-stability diagnostics along the planned $N=4m$, $kappa=5$
    refinement. Every measured norm, sum, and time step is left empty.],
  [],
) <tab-numerical-strong>

== Numerical-history diagnostics

For the same runs, record $Lambda_h$ from @hist-history and
$hat(Gamma)_h$ from @hist-full-Gamma. The first quantity is uniformly bounded for the exactly divergence-free
family by @thm-original and checks the coefficient used in its proof.
The second applies to either family and includes the two startup loads.
Use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$ when computing
the latter quantity. The velocity maximum norm is evaluated as described
above, and $norm(nabla Y_n)_(L^4)$ is evaluated by integrating
$abs(nabla Y_n)^4$ elementwise. For piecewise quadratic velocities this
integrand is polynomial of degree four.

#result-table(
  (0.8fr, 0.7fr, 0.8fr, 1.4fr, 1.4fr),
  ([Pair], [$m$], [$N$], [$Lambda_h$], [$hat(Gamma)_h$]),
  (
    ([TH], [16], [64], blank, blank),
    ([TH], [32], [128], blank, blank),
    ([TH], [64], [256], blank, blank),
    ([SV], [16], [64], blank, blank),
    ([SV], [32], [128], blank, blank),
    ([SV], [64], [256], blank, blank),
  ),
  [Blank numerical-history diagnostics for the strong-stability runs.
    Uniformly bounded histories give the sufficient criteria in
    @thm-history-error and @prop-history-strong.],
  [],
) <tab-numerical-history>

Also record these quantities in the independent-refinement sweep.
For Scott–Vogelius, the first history sum tests an analytic bound already
proved without a coupling condition. The second history sum is a separate
strong-regularity diagnostic. For Taylor–Hood, these measurements can be
compared with the sufficient mixed-space convergence condition.


= Conclusions <sec-conclusions>

For the original exactly divergence-free finite element setting, the
exponential-SAV Crank–Nicolson method has uniform nodal $H^1$ stability
and second-order temporal convergence for solenoidal $H_0^1$ initial data.
The time step must be sufficiently small in terms of the fixed data, but
no relation between the time and space steps is required.
Unique solvability and the joint energy identity hold for every positive step.

The proof follows the original consistency, error-energy and Gronwall
argument. The essential addition is the localized squared-error bound
$C tau^4 sigma(t_n)^(4alpha-3)$. Combined with the $H^1$ resolvent estimate,
it makes the nonlinear contribution to the stability induction $O(tau)$.
The nonsmooth residual has bounded unweighted sum and contributes a constant
independent of the induction bound. Choosing that bound before the time step
therefore completes the proof. The resulting total velocity error is
$C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.
The original grading requirement $alpha>3/4$ suffices throughout.

For weakly divergence-free mixed spaces, the separate inverse argument gives
a convergence theorem under $tau^2<=c_epsilon h^(1+epsilon)$ for fixed
$epsilon in (0,1/2]$. The maximum-norm and strong Stokes estimates retain
the additional conditions stated in @thm-main. The numerical protocol
compares the exactly divergence-free family with a weakly divergence-free
family, tests independent space–time refinement, and records the relevant
energy and regularity quantities. All measured results remain to be supplied.

#set heading(numbering: "A.1")
#counter(heading).update((0,))
= Weighted semidiscrete smoothing <sec-appendix>

We prove @lem-smoothing, including the weakly divergence-free case.
For the time-derivative estimates in this appendix, set
$y=partial_t bold(v)_h$ and $eta=partial_(t t) bold(v)_h$.
For each fixed $h$, @eq-semidiscrete is a smooth finite-dimensional ODE.
Its $L^2$ energy identity prevents finite-time blowup, so its solution and
time derivatives exist on $[0,T]$.
All positive-power time-weighted initial boundary terms used below are zero
for this fixed $h$. No uniform bound on the unweighted initial derivatives
is presumed. We show explicitly that the resulting estimates have constants
independent of $h$.

== Basic energy and the first unweighted integral

Testing the semidiscrete equation by $bold(v)_h$ gives
$ 1/2 dif/(dif t) norm(bold(v)_h)^2+nu norm(bold(v)_h)_1^2=0. $ <eq-app-energy>
The strong convection estimate @eq-B-L2 with equal arguments yields
$
  norm(B_h (bold(v)_h,bold(v)_h))<=C norm(bold(v)_h)^(1/2)norm(bold(v)_h)_1 norm(A_h bold(v)_h)^(1/2).
$ <eq-app-convection>
Testing by $A_h bold(v)_h$ and applying Young's inequality gives, for
$g(t)=norm(bold(v)_h (t))_1^2$,
$ g'(t)+nu norm(A_h bold(v)_h)^2<=C_nu norm(bold(v)_h)^2 g(t)^2. $ <eq-app-H1-diff>
This is an inequality of the form $g'<=f(t)g$ with
$f(t)=C_nu norm(bold(v)_h (t))^2 g(t)$.
The integral of $f$ is bounded by @eq-app-energy.
Since $g(0)<=C norm(bold(v)^0)_1^2$ by @eq-Ph-stable, Gronwall's inequality first
controls $sup g$. Integrating @eq-app-H1-diff then controls the Stokes term:
$ sup_(0<=t<=T) norm(bold(v)_h (t))_1^2+integral_0^T norm(A_h bold(v)_h (t))^2 dif t<=C. $ <eq-app-base>
No smallness assumption on the data is used.
The equation, @eq-app-convection, and Cauchy–Schwarz in time now imply
$
  integral_0^T norm(y(t))^2 dif t
  <=C integral_0^T lr((norm(A_h bold(v)_h (t))^2+norm(B_h (bold(v)_h (t),bold(v)_h (t)))^2)) dif t<=C.
$ <eq-app-y-integral>

== The first time derivative

Differentiate once:
$ y'+nu A_h y+B_h (bold(v)_h,y)+B_h (y,bold(v)_h)=0. $ <eq-app-y-equation>
For any $v in dot(bold(X))_h$, the skew form and two-dimensional interpolation give
$
  abs(b(v,bold(v)_h,v))
  <=C norm(bold(v)_h)_1 norm(v)norm(v)_1
  +C norm(bold(v)_h)_(L^4)norm(v)^(1/2)norm(v)_1^(3/2)
  <=nu/2 norm(v)_1^2+C norm(v)^2.
$ <eq-app-linear-energy>
The constant is bounded by @eq-app-base.
This estimate retains the divergence correction in the weakly divergence-free
case. Since $b(bold(v)_h,y,y)=0$, testing @eq-app-y-equation by $y$ gives
$ dif/(dif t)norm(y)^2+nu norm(y)_1^2<=C norm(y)^2. $
Multiply by $t$ and integrate from zero to $t$. The derivative of the weight
produces $integral_0^t norm(y(s))^2 dif s$, which is controlled by
@eq-app-y-integral. Therefore
$ t norm(y(t))^2+integral_0^t s norm(y(s))_1^2 dif s<=C. $ <eq-app-y-L2>

We also need a strong estimate for the linearized operator. For $v in dot(bold(X))_h$,
@eq-B-L2, Poincaré's inequality, and @eq-app-base give
$
  norm(B_h (bold(v)_h,v)+B_h (v,bold(v)_h))
  <=C norm(v)_1^(1/2)norm(A_h v)^(1/2).
$ <eq-app-linear-strong>
In particular, the divergence correction involving $(nabla dot v)bold(v)_h$ is
estimated by $norm(nabla v)_(L^4)norm(bold(v)_h)_(L^4)$; a uniform maximum norm of
$bold(v)_h$ is not used.
Test @eq-app-y-equation by $A_h y$ and apply Young's inequality:
$ dif/(dif t)norm(y)_1^2+nu norm(A_h y)^2<=C norm(y)_1^2. $
After multiplication by $t^2$, the weight derivative is
$2t norm(y)_1^2$. Thus @eq-app-y-L2 yields
$ t^2 norm(y(t))_1^2+integral_0^t s^2 norm(A_h y(s))^2 dif s<=C. $ <eq-app-y-H1>
Finally, @eq-app-y-equation and @eq-app-linear-strong imply
$ norm(eta)^2<=C(norm(A_h y)^2+norm(y)_1^2). $
Consequently
$ integral_0^T s^2 norm(eta(s))^2 dif s<=C. $ <eq-app-eta-integral>
This estimate supplies the derivative-of-weight term in the next step.

== The second time derivative in the energy norm

Differentiate @eq-app-y-equation:
$ eta'+nu A_h eta+B_h (bold(v)_h,eta)+B_h (eta,bold(v)_h)=-2B_h (y,y). $ <eq-app-eta-equation>
For a general weakly divergence-free space, Hölder's inequality applied to
the skew form gives
$
  norm(B_h (y,y))_(-1,h)
  <=C(norm(y)_(L^4)norm(y)_1+norm(y)_(L^4)^2).
$
Hence
$
  norm(B_h (y,y))_(-1,h)^2
  <=C(norm(y)norm(y)_1^3+norm(y)^2 norm(y)_1^2).
$ <eq-app-forcing-dual>
The pointwise consequences of @eq-app-y-L2 and @eq-app-y-H1 are
$norm(y(t))<=C t^(-1/2)$ and $norm(y(t))_1<=C t^(-1)$.
They show that
$ t^3 norm(B_h (y(t),y(t)))_(-1,h)^2<=C(t^(-1/2)+1), $ <eq-app-forcing-weight>
which is integrable at zero.

Testing @eq-app-eta-equation by $eta$, repeat @eq-app-linear-energy with
$nu/4$ in place of $nu/2$, and allocate another $nu/4$ to the forcing term.
This yields
$
  dif/(dif t)norm(eta)^2+nu norm(eta)_1^2
  <=C norm(eta)^2+C norm(B_h (y,y))_(-1,h)^2.
$
Multiply by $t^3$ and integrate. The term from differentiating $t^3$ is
$3integral_0^t s^2 norm(eta(s))^2 dif s$ and is bounded by
@eq-app-eta-integral. Also
$integral_0^t s^3 norm(eta(s))^2 dif s
<=T integral_0^t s^2 norm(eta(s))^2 dif s<=C$.
The weighted forcing is bounded by @eq-app-forcing-weight. Thus
$ t^3 norm(eta(t))^2+integral_0^t s^3 norm(eta(s))_1^2 dif s<=C. $ <eq-app-eta-L2>

== The second time derivative in the $H^1$ norm

From @eq-app-y-equation and @eq-app-linear-strong,
$ nu norm(A_h y)<=norm(eta)+C norm(y)_1^(1/2)norm(A_h y)^(1/2). $
Absorbing the last term gives
$ norm(A_h y(t))<=C(norm(eta(t))+norm(y(t))_1)<=C_T t^(-3/2), $ <eq-app-Ay>
where @eq-app-eta-L2 and @eq-app-y-H1 were used.
The strong convection estimate now implies
$
  norm(B_h (y(t),y(t)))
  <=C norm(y(t))^(1/2)norm(y(t))_1 norm(A_h y(t))^(1/2)
  <=C_T t^(-2).
$ <eq-app-forcing-strong>
Test @eq-app-eta-equation by $A_h eta$. The linearized terms are controlled
by @eq-app-linear-strong, and the forcing by @eq-app-forcing-strong.
After Young's inequality,
$
  dif/(dif t)norm(eta)_1^2+nu norm(A_h eta)^2
  <=C norm(eta)_1^2+C_T t^(-4).
$
Multiply by $t^4$ and integrate.
The weight derivative is controlled by @eq-app-eta-L2, as is the remaining
linear term because $s^4<=T s^3$ on $[0,T]$.
The forcing becomes a bounded constant after multiplication by $t^4$. We obtain
$ t^4 norm(eta(t))_1^2+integral_0^t s^4 norm(A_h eta(s))^2 dif s<=C. $ <eq-app-eta-H1>
This proves $norm(partial_(t t) bold(v)_h (t))_1<=C_T t^(-2)$.

To finish the remaining Stokes estimate, the original equation and
@eq-app-convection give
$ nu norm(A_h bold(v)_h)<=norm(y)+C norm(A_h bold(v)_h)^(1/2). $
Absorption and @eq-app-y-L2 yield
$ norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))<=C_T t^(-1/2). $
Together with @eq-app-base, @eq-app-y-H1, and @eq-app-eta-H1, these are the
claims of @lem-smoothing. Replacing $t$ by $sigma(t)=min(1, t)$ only changes
constants on the fixed interval $[0,T]$.
All constants depend on uniform spatial inequalities and the initial $H^1$
norm, not on the possibly large fixed-$h$ values of $partial_t bold(v)_h (0)$ or $partial_(t t) bold(v)_h (0)$.
#h(1fr) $square$

#pagebreak(weak: true)
#bibliography(bytes(bib-data.text), style: "springer-mathphys")

