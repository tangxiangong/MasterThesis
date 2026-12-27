// The numerical section reads the checked tables and plots in GradedCNSAV/results.
// Compile: typst compile nonsmooth_cn_sav.typ nonsmooth_cn_sav.pdf
// Tested with the Typst 0.15.2 Python package; no LaTeX installation is needed.
// Math: separate scripts from following domain parentheses, e.g. L^infinity (Omega)^2.
// Quotient spaces use 'slash'; '/' is reserved for mathematical fractions.
// Separate a divergence dot from parentheses: 'dot (...)', not the accent 'dot(...)'.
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
#let data(name) = csv("GradedCNSAV/results/" + name + ".csv", row-type: dictionary)
#let dec(x, digits: 4) = if x == "" [—] else { str(calc.round(float(x), digits: digits)) }
#let sci(value) = {
  let x = float(value)
  if x == 0 { return [0] }
  let e = int(calc.floor(calc.log(calc.abs(x))))
  let y = calc.round(x / calc.pow(10., e), digits: 3)
  if calc.abs(y) >= 10 { e += 1; y /= 10 }
  $#y times 10^(#e)$
}
#let result-table(headers, rows, caption) = figure(
  {
    set text(size: 9pt)
    show math.equation: set text(size: 9pt)
    table(
      columns: headers.len(), align: right + horizon, inset: (x: 4pt, y: 4pt),
      stroke: none,
      table.hline(stroke: 0.65pt),
      table.header(..headers),
      table.hline(stroke: 0.35pt),
      ..rows.flatten(),
      table.hline(stroke: 0.65pt),
    )
  },
  caption: caption, kind: table, placement: none,
)

#let bib-data = ```yaml
SonnerRichter2020:
  type: Article
  title: "Second Order Pressure Estimates for the Crank–Nicolson Discretization of the Incompressible Navier–Stokes Equations"
  author: ["Sonner, Florian", "Richter, Thomas"]
  date: 2020
  page-range: 375-409
  serial-number:
    doi: "10.1137/18M1234813"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 58
    issue: 1
GrisvardConvex:
  type: Chapter
  title: "Second-Order Elliptic Boundary Value Problems in Convex Domains"
  author: "Grisvard, Pierre"
  date: 2011
  page-range: 132-181
  serial-number:
    doi: "10.1137/1.9781611972030.ch3"
  parent:
    type: Book
    title: "Elliptic Problems in Nonsmooth Domains"
    publisher: "SIAM"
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
  belongs to the solenoidal subspace of $H_0^1 (Omega)^2$.
  Two backward Euler–SAV steps precede the Crank–Nicolson steps on a mesh
  graded near zero with exponent $3/4<alpha<1$. Exactly divergence-free
  elements also admit the endpoint $alpha=3/4$. We prove unique
  solvability and unconditional joint energy stability. For sufficiently
  small time steps, both exactly and weakly divergence-free conforming
  spaces give uniform nodal $H^1$ stability and second-order temporal
  convergence without a relation between the mesh sizes.
  With $sigma(t)=min(1,t)$, the total velocity error in $L^2$ is bounded by
  $C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.
  The proof sums the midpoint error dissipation over successive time
  intervals whose lengths double. This separates the small initial-layer
  error in $L^2$ from a later contribution that is small in $H^1$.
  In the weakly divergence-free case this split controls the extra divergence term.
  A spectral decomposition gives a mesh-independent maximum-norm bound
  on the temporal error. The combined discrete Stokes and time-difference
  estimate holds precisely when the first explicit convective load is
  bounded in $L^2$ after multiplication by the square root of the startup step.
  Energy stability allows impulsive loads. With exact interval averages
  the error bounds extend to singular forces, including $t^(-q) g$ for
  $g in L^2 (Omega)^2$ and $0<q<1/2$. A counterexample shows why time
  regularity away from zero matters. With first-order pressure approximation
  the time-integrated pressure error is $O(h+tau^2)$ uniformly on
  arbitrary time intervals. A Stokes trace estimate gives $O(sqrt(h)+tau)$ for interval
  means under the stated Neumann and space assumptions. Taylor–Hood and Scott–Vogelius
  computations illustrate the estimates.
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

For nonsmooth initial data, Hill and Süli established a time-weighted
finite element error estimate @HillSuli2000. We derive the spatial
estimate below under the stated Stokes regularity hypothesis.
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

The principal result is second-order temporal convergence and uniform
nodal $H^1$ stability for both exactly and weakly divergence-free spaces.
We measure the velocity and exponential SAV errors in a single energy.
Averaging the semidiscrete equations
over a time step reduces consistency to second derivative estimates.
The resulting residual has the weight $sigma(t)^(-2)$ near zero.
The grading range $3/4<alpha<1$ permits a localized bound of order
$tau^4 sigma(t_n)^(4alpha-3)$ for the squared error and its accumulated
midpoint dissipation. At the critical exponent $alpha=3/4$, integration
of the squared Taylor remainder avoids a logarithmic loss. In that case
we close the argument using exact divergence freedom.

This localization is important because Crank–Nicolson controls the average
of consecutive errors, while the explicit convection uses past nodes.
Writing each nodal error as an alternating sum of averages and grouping
these averages by time scale yields a bound in $H^1$. Splitting the sum
at time $2tau$ then gives a higher-order bound on the quadratic error
in the skew convective form. This step works even when the velocity
satisfies the divergence constraint only against the discrete pressures.

@sec-space gives the spatial estimates and @sec-scheme the discrete method.
@sec-main states the results. @sec-consistency estimates the residuals and
@sec-error proves the temporal error theorem. @sec-strong treats additional
norms. @sec-force extends the results to prescribed body forces.
@sec-pressure recovers the mixed pressure and estimates its error.
@sec-numerics presents the experiments. The weighted smoothing
argument appears in @sec-appendix.

= Functional setting and spatial approximation <sec-space>

== Continuous problem and notation

Let $Omega subset RR^2$ be a bounded polygonal domain for which the Dirichlet
Stokes problem has the regularity estimate
$norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(f)$.
With a prescribed body force $f$ the equations are
$
  cases(
    partial_t bold(v) - Delta bold(v) + (bold(v) dot nabla)bold(v) + nabla p = f & "in " Omega times (0,T],
    nabla dot bold(v) = 0 & "in " Omega times (0,T],
    bold(v) = 0 & "on " partial Omega times (0,T],
    bold(v)(0)=bold(v)^0 & "in " Omega,
  )
$ <eq-pde>
where $T>0$ is fixed. We first prove the estimates for $f=0$ through
@sec-strong. For nonzero loads, @sec-force gives the interval averages,
the work identity and the hypotheses for each error estimate. Define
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
They may depend on $Omega,T$, the initial $H^1$ norm, the fixed grading
parameter, and the uniform spatial approximation and time-mesh constants.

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
    <=C h^s norm(bold(v))_(H^s), quad s=1,2.
  $ <eq-fortin-approx>
+ *Pressure approximation.* For $pi in H^1 slash RR$ the mean-zero
  representative has an approximant $pi_h in Q_h$ with
  $norm(pi-pi_h)<=C h norm(pi)_(H^1 slash RR)$.
  The velocity analysis on exactly divergence-free kernels does not need this property.

Define
$ dot(bold(X))_h={bold(v)_h in bold(X)_h:(nabla dot bold(v)_h,q_h)=0 " for every " q_h in Q_h}. $ <eq-Vh>
The divergence inclusion
$ nabla dot bold(X)_h subset Q_h, $ <eq-original-divergence-inclusion>
implies $dot(bold(X))_h subset dot(bold(X))$ by taking
$q_h=nabla dot bold(v)_h$ in the discrete constraint. In both this case
and the weakly divergence-free case we use @eq-trilinear.
The standard Taylor–Hood family is weakly divergence-free under the stated
mesh and projection hypotheses; it should not be treated as exactly
divergence-free. Divergence-free pairs on barycentric refinements provide
examples of the exactly divergence-free setting, subject to the approximation assumptions
above @GuzmanNeilan2018.

For solenoidal $v in H^2 inter bold(X)$ and $pi in H^1 slash RR$, the
velocity $R_h (v,pi) in dot(bold(X))_h$ of the mixed Stokes projection
is characterized by the error $e=v-R_h (v,pi)$ satisfying
$
  (nabla e,nabla w_h)=(pi,nabla dot w_h), quad w_h in dot(bold(X))_h.
$
We claim
$
  norm(e)+h norm(e)_1<=C h^2 (norm(v)_(H^2)+norm(pi)_(H^1 slash RR)).
$ <eq-stokes-approx>
Indeed, take $w_h=Pi_h v-R_h (v,pi)$, subtract $pi_h$ from $pi$ in the
pairing and use @eq-fortin-approx. This yields
$norm(w_h)_1<=norm(Pi_h v-v)_1+C norm(pi-pi_h)$ and hence the energy bound.
For the mass bound let $(z,xi)$ solve the continuous Stokes problem with
load $e$. Since $e$ is orthogonal in divergence to $Q_h$ and $Pi_h z$
belongs to the discrete kernel,
$
  norm(e)^2 & =(nabla e,nabla(z-Pi_h z))-(xi-xi_h,nabla dot e) \
            & quad +(pi-pi_h,nabla dot (Pi_h z-z)) \
            & <= C (h norm(e)_1+h^2 norm(pi)_(H^1 slash RR))norm(e).
$
Here $xi_h$ approximates $xi$ in $Q_h$, and Stokes regularity bounds
$norm(z)_(H^2)+norm(xi)_(H^1 slash RR)$ by $C norm(e)$. In an exactly
divergence-free kernel all pressure pairings vanish identically.
The velocity analysis below only uses the $s=1$ case of @eq-fortin-approx and
@eq-stokes-approx on Stokes solutions. When the latter estimate is
available directly, the $s=2$ Fortin and pressure approximation
properties can therefore be omitted.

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
  For any fixed $0<epsilon<1$, set $r=2/(1-epsilon)$. Then
  $
    norm(B_h (a,b))_(-1,h)+norm(B_h (b,a))_(-1,h)
    & <=C_epsilon norm(a)_(L^r)norm(b)_1 \
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon norm(b)_1.
  $ <eq-B-product>
] <lem-discrete>

#proof[
  We give a variant of the discrete interpolation argument in
  @LMW2021, Lemma 3.2. Solve the Stokes problem with
  right-hand side $A_h bold(v)_h$ and write $z$ for its velocity.
  Its mixed Stokes projection has velocity $bold(v)_h$ by @eq-operators.
  With $D=norm(A_h bold(v)_h)$, regularity, @eq-stokes-approx and @eq-inverse give
  $
    norm(z)_(H^2)<=C D, quad norm(z-bold(v)_h)_1<=C h D, quad
    norm(z)_1<=norm(bold(v)_h)_1+C h D<=C norm(bold(v)_h)_1.
  $
  Let $P_0$ take elementwise means. It contracts $L^4$, and
  $norm(nabla z-P_0 nabla z)<=C h D$ by the local Poincaré inequality.
  Apply the inverse inequality on each triangle to the polynomial
  $nabla bold(v)_h-P_0 nabla z$. Summing and using continuous interpolation gives
  $
    norm(nabla bold(v)_h)_(L^4)
    & <=norm(nabla z)_(L^4)+C h^(-1/2)norm(nabla bold(v)_h-P_0 nabla z) \
    & <=C norm(z)_1^(1/2)D^(1/2)+C h^(1/2)D
    <=C norm(bold(v)_h)_1^(1/2)D^(1/2).
  $
  For the second inequality, the continuous two-dimensional
  Gagliardo–Nirenberg inequality and the first inequality give
  $
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/3)norm(nabla bold(v)_h)_(L^4)^(2/3)
    <=C norm(bold(v)_h)^(1/3)norm(bold(v)_h)_1^(1/3)norm(A_h bold(v)_h)^(1/3).
  $
  Now use $norm(bold(v)_h)_1^2=(A_h bold(v)_h,bold(v)_h)<=norm(A_h bold(v)_h)norm(bold(v)_h)$.
  This proof does not require $L^infinity$ stability of either projection.

  The continuous embeddings $H_0^1->L^4$ and the skew form give @eq-B111.
  For @eq-B-linear, write
  $
    b(d,x,bold(v))
    =1/2 (((d dot nabla)x,bold(v))-((d dot nabla)bold(v),x)).
  $
  Hölder's inequality bounds the two terms by
  $C norm(d)(norm(nabla x)_(L^4)+norm(x)_(L^infinity))norm(bold(v))_1$.
  In the other order, integration by parts gives
  $
    b(x,d,bold(v))=-((x dot nabla)bold(v),d)-1/2 ((nabla dot x)bold(v),d).
  $
  Thus @eq-B-linear holds even with the sum of the two individual norms
  on the left. Both pairing estimates also hold for continuous arguments in
  $bold(X)$ whenever the displayed right-hand sides are finite.
  The strong estimate @eq-B-L2 follows from
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <=C (norm(a)_(L^4)norm(nabla b)_(L^4)
      +norm(a)_1 norm(b)_(L^infinity))
  $
  and @eq-discrete-GN.

  For @eq-B-product use the same two identities with $d=a$ and $x=b$.
  Set $q=2/epsilon$ so that $1/r+1/2+1/q=1$. Terms differentiated on $b$
  are bounded by $C norm(a)_(L^r) norm(b)_1 norm(bold(v))_(L^q)$, and
  terms differentiated on $bold(v)$ by $C norm(a)_(L^r) norm(b)_(L^q) norm(bold(v))_1$.
  Use $H_0^1 -> L^q$ and two-dimensional interpolation for $norm(a)_(L^r)$.
  Keeping $epsilon>0$ avoids the false endpoint embedding into $L^infinity$.
]

== Semidiscrete solution and initial-layer estimates

Let $bold(v)_h (t) in dot(bold(X))_h$ be the exact solution of the finite element
semidiscretization
$
  partial_t bold(v)_h (t)+A_h bold(v)_h (t)
  +B_h (bold(v)_h (t),bold(v)_h (t)) & =0, \
                       bold(v)_h (0) & =bb(P)_h bold(v)^0.
$ <eq-semidiscrete>
Its exact scalar companion is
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
time-derivative bounds appear in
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
  Hill and Süli @HillSuli2000, Theorem 4.5, give this estimate under
  their domain and approximation hypotheses. Their polygonal case assumes
  convexity. We give a direct argument using the Stokes estimate in @sec-space.

  *Continuous bounds.* Write $u=bold(v)$, $U=bold(v)_h$,
  $F=(u dot nabla)u$, and $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$.
  On $0<t<=T$ the continuous solution satisfies
  $
    norm(u)_1+t^(1/2) (norm(u)_(H^2)+norm(u_t))
    +t norm(u_t)_1+t^(3/2) norm(u_(t t))<=C.
  $ <eq-continuous-weights>
  Indeed, apply the argument of @sec-appendix through @eq-app-eta-L2 to
  Galerkin approximations in the first Stokes eigenvectors. The initial
  projection contracts the energy norm. The Stokes operator on each span
  is the restriction of the continuous operator, so the usual interpolation
  inequalities and Stokes regularity give @eq-discrete-GN there. Absorption
  in the equation gives the $H^2$ bound as at the end of the appendix.
  The bounds in $L^infinity (0,T;H_0^1)$ and @eq-app-y-integral give
  compactness in $C([0,T];L^2)$ by spatial compactness and equicontinuity.
  Interpolating with the $L^2 (0,T;H^2)$ bound gives strong convergence
  along a subsequence in $L^2 (0,T;H^1)$. This passes the convection term
  against each eigenvector and identifies the initial value. The difference
  energy estimate as in @eq-app-linear-energy gives uniqueness. Weak
  compactness on intervals away from zero gives @eq-continuous-weights
  almost everywhere. For the time integration below one may work on
  any compact positive-time interval. Applying the same spectral argument
  through @eq-app-eta-H1 there bounds $u_t$ in $L^infinity (H^2)$ and
  $u_(t t)$ in $L^infinity (H^1) inter L^2 (H^2)$. The twice differentiated
  equation then gives $u_(t t t) in L^2 (L^2)$ on that interval.
  Consequently $u_(t t)$ is continuous in $L^2$ and $u_t$ is continuous
  in $H^1$. These local assertions also hold across $T$ by taking a
  longer time interval in the unforced problem.

  Hence $M(u)+M(U)<=C t^(-1/4)$ by interpolation and @lem-smoothing.
  Put $g=-u_t-F$, retaining the full force. We have
  $
    norm(g(t))<=C t^(-1/2), quad norm(g'(t))<=C t^(-3/2),
  $
  since $norm(F')<=C M(u) norm(u_t)_1$. Let $K$ be the continuous Stokes
  velocity solution operator on arbitrary $L^2$ loads,
  and $K_h=A_h^(-1)bb(P)_h$. In particular $K g=u$.
  Stokes regularity, @eq-stokes-approx and best approximation imply
  $norm(K_h-bb(P)_h K)_(L^2 arrow L^2)<=C h^2$.
  Indeed, if the continuous Stokes solution for a load $g$ is $(u,p)$, then
  $K_h g=R_h (u,p)$. Testing with a discrete solenoidal $w_h$ gives
  $
    (nabla K_h g,nabla w_h)=(g,w_h)
    =(nabla u,nabla w_h)-(p,nabla dot w_h).
  $
  Thus the comparison retains the pressure for weakly divergence-free spaces.

  *Time integration of the projection error.* Put
  $r=(K_h-bb(P)_h K)g$ and $d=U-bb(P)_h u$. Then
  $
    d'+A_h d=A_h r+bb(P)_h F-B_h (U,U), quad d(0)=0, \
    norm(r(t))+t norm(r'(t))<=C h^2 t^(-1/2).
  $
  The derivative bound gives a locally absolutely continuous representative
  of $g$ on $(0,T]$. Hence $u=K g$ is continuous in $H^2$ there, and
  $r$ is continuous in $L^2$. In particular $F'$ and $g'$ are continuous
  in $L^2$ at positive times by the product estimate above.
  Write $E_h (s)=exp(-s A_h)$. In the mild formula for $d$, integrate
  the term containing $r$ by parts on the second half only,
  $
    & integral_0^t A_h E_h (t-s) r(s) dif s \
    & quad = integral_0^(t/2) A_h E_h (t-s) r(s) dif s
      +r(t)-E_h (t/2) r(t/2)-integral_(t/2)^t E_h (t-s) r'(s) dif s.
  $
  Its norm is at most
  $C h^2 (t^(-1) integral_0^(t/2) s^(-1/2) dif s+t^(-1/2)
  +integral_(t/2)^t s^(-3/2) dif s)<=C h^2 t^(-1/2)$,
  using $norm(A_h E_h (s))<=C/s$.

  *Nonlinear term.* Write $e=U-u$. The force difference paired with
  $w_h$ equals $-b(e,u,w_h)-b(U,e,w_h)$. The individual bounds in the
  proof of @eq-B-linear give a dual norm at most $C t^(-1/4)norm(e)$.
  Since $norm(E_h (s)z)<=C s^(-1/2)norm(z)_(-1,h)$ by spectral calculus,
  adding $norm(u-bb(P)_h u)<=C h^2 t^(-1/2)$ gives
  $
    norm(e(t))<=C h^2 t^(-1/2)
    +C integral_0^t (t-s)^(-1/2)s^(-1/4)norm(e(s)) dif s.
  $
  For $Z(t)=sup_(0<s<=t) s^(1/2)norm(e(s))$, scaling the integral to
  $(0,1)$ gives $Z(t)<=C h^2+C t^(1/4) Z(t)$ because
  $integral_0^1 (1-r)^(-1/2)r^(-3/4) dif r$ is finite.
  Absorb the last term up to a fixed $t_*>0$. For $t>=t_*$ the integral
  over $(0,t_*)$ is $O(h^2)$, and $s^(-1/4)$ is bounded on the rest.
  Iterating once convolves $s^(-1/2)$ with itself, giving the constant
  $pi$. Gronwall's inequality now yields $Z(T)<=C h^2$.
  Finally, @eq-stokes-approx for the load $g(t)$ gives
  $norm(u-K_h g)+h norm(u-K_h g)_1<=C h^2 t^(-1/2)$.
  Apply @eq-inverse to $U-K_h g$ and add the projection error to obtain
  the gradient estimate.
]

= The graded CN–SAV method <sec-scheme>

== Time mesh and extrapolation

Let $0=t_0<t_1<dots<t_N=T$, $tau_n=t_n-t_(n-1)$, and
$tau=max_(1<=n<=N) tau_n$. Fix
$ 3/4<=alpha<1, quad kappa=1/(1-alpha)>=4. $ <eq-alpha>
At $alpha=3/4$ we require $dot(bold(X))_h subset dot(bold(X))$.
For $alpha>3/4$ we allow either divergence regime.
We use meshes satisfying
$
  tau_1=tau_2=delta asymp T(tau/T)^kappa, quad
  tau_n asymp tau(t_(n-1)/T)^alpha quad (n>=3),
$ <eq-grading>
with uniformly bounded adjacent step ratios and
$t_n asymp t_(n-1) asymp t_(n-2)$ for $n>=3$.
Here and below, $a asymp b$ means two-sided inequalities with positive constants
independent of $N$. These conditions also bound the reciprocal step
ratios. For $n>=4$ use @eq-grading and node comparability, and for
$n=3$ use $tau delta^alpha asymp delta$.

For implementation, an explicit mesh with these properties is
$ a_n=1+(n-2)/kappa, quad D_N=1+a_N^kappa, quad delta=T/D_N, $
$
  t_0=0, quad t_1=delta, quad
  t_n=delta(1+a_n^kappa) quad (2<=n<=N).
$ <eq-explicit-grid>
It reaches $T$ exactly and has $tau_1=tau_2=delta$; no terminal step is truncated.
The mean value theorem gives $tau_n=delta xi_n^(kappa-1)$ with
$xi_n in (a_(n-1),a_n)$ for $n>=3$.
The third step has ratio $tau_3/tau_2=(1+1/kappa)^kappa-1 in (1,exp(1)-1)$.
For $n>=4$, compare the integrals of $x^(kappa-1)$ over two consecutive
intervals of length $1/kappa$ translated onto each other. The pointwise
ratio $(1+1/(kappa x))^(kappa-1)$ lies between $1$ and $exp(1)$ for $x>=1$,
so $1<=tau_n/tau_(n-1)<exp(1)$.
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
    overline(partial)_tau bold(v)_h^n+A_h bold(v)_h^n+frac(S_h^n, exp(-t_n/T)) B_h (bold(v)_h^(n-1),bold(v)_h^(n-1))=0,
    overline(partial)_tau S_h^n+S_h^n/T=frac(b(bold(v)_h^(n-1),bold(v)_h^(n-1),bold(v)_h^n), exp(-t_n/T)),
  ) quad n=1,2.
$ <eq-startup>
For $n>=3$, use
$
  cases(
    overline(partial)_tau bold(v)_h^n+A_h overline(bold(v))_h^n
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
    +2tau_n norm(bold(v)_h^n)_1^2+(2tau_n)/T abs(S_h^n)^2=0.
  $ <eq-energy-BE>
  At the Crank–Nicolson steps,
  $
    E^n-E^(n-1)
    +2tau_n norm(overline(bold(v))_h^n)_1^2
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
  $ tau_n^(-1) (norm(W)^2+Z^2)+theta norm(W)_1^2+(theta/T) Z^2=0, $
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
  L_n=I+theta tau_n A_h, quad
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

#statement([Theorem], title: [Temporal error and nodal stability without mesh coupling])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$,
  and @eq-alpha–@eq-grading with the stated step ratios and node comparability.
  At the endpoint $alpha=3/4$ assume exact divergence freedom.
  There exist constants $tau_0>0$ and $C>0$, depending only on the fixed data
  and the approximation and grading constants, such that, for
  $0<tau<=tau_0$ and every admissible spatial mesh,
  $
    max_(0<=n<=N) norm(bold(v)_h^n)_1<=C, quad
    sum_(n=3)^N tau_n norm(tilde(bold(v))_h^n)_1^2<=C.
  $ <uc-nodal-stability>
  For each $1<=m<=N$ define the error dissipation
  $
    cal(D)_m & =sum_(n=1)^(min(2,m)) tau_n
      lr((norm(bold(e)_(bold(v))^n)_1^2+frac(1, T)abs(e_S^n)^2)) \
    & quad +sum_(n=3)^m tau_n
      lr((norm(overline(bold(e))_(bold(v))^n)_1^2
          +frac(1, T)abs(overline(e)_S^n)^2)).
  $ <uc-dissipation>
  Empty sums are zero. The localized estimate is
  $
    max_(0<=j<=m) cal(E)^j+cal(D)_m<=C tau^4 sigma(t_m)^(4alpha-3).
  $ <uc-local-error>
  Consequently, at each positive-time node $1<=n<=N$,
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

#statement([Theorem], title: [Maximum norm and a criterion for strong stability])[
  Under the hypotheses of @thm-original, for sufficiently small $tau$
  independent of $h$, both families satisfy
  $
    max_(1<=n<=N) norm(bold(e)_(bold(v))^n)_(L^infinity)
    + max_(1<=n<=N) sigma(t_n)^(1/4) norm(bold(v)_h^n)_(L^infinity)<=C.
  $ <eq-main-nodes>
  Define the initial convective load and its weighted squared norm by
  $
    G_1=B_h (bb(P)_h bold(v)^0,bb(P)_h bold(v)^0), quad
    I_h=delta norm(G_1)^2.
  $ <eq-initial-load>
  With $Q_n$ as in @eq-elimination, put
  $
    cal(S)_N=sum_(n=1)^N tau_n lr((
       norm(A_h Q_n)^2+norm(overline(partial)_tau bold(v)_h^n)^2
       +abs(overline(partial)_tau S_h^n)^2)).
  $ <eq-main-strong>
  There exist $c,C>0$ independent of both discretizations such that
  $
    c I_h <= cal(S)_N <= C(1+I_h).
  $ <eq-initial-criterion>
  In particular, uniform boundedness of $I_h$ is necessary and sufficient
  for uniform boundedness of $cal(S)_N$. A sufficient mesh condition is
  $delta(1+abs(ln h))<=K$ for fixed $K$.
] <thm-main>

The maximum-norm estimate has no mesh condition. The strong sum uses
the startup nodes and the Crank–Nicolson averages. Only the first
explicit load involves the unfiltered initial projection.
@sec-history-error gives separate bounds in terms of the computed velocities.

= Consistency by averaging in time <sec-consistency>

Use the same stage notation for both types of steps.

#block(breakable: false)[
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
Write $u(t)=bold(v)_h (t)$, $s(t)=S_h (t)$ and $F(t)=B_h (u(t),u(t))$ in this section.
Denote the integral average of $w$ over a step by
$ I_n w=frac(1,tau_n) integral_(t_(n-1))^(t_n) w(t) dif t. $
Substituting the exact samples into the two numerical equations, with both
coupling terms on the left, defines the defects $R_(bold(v))^n,R_S^n$.
Since the difference quotient is the integral average of the derivative,
@eq-semidiscrete and $s'=-s/T$ give the exact identities
$
  R_(bold(v))^n & =A_h (q_n-I_n u)+beta_n zeta_n B_h (X_n,X_n)-I_n F, \
          R_S^n & =(zeta_n-I_n s)/T-beta_n b(X_n,X_n,q_n-X_n).
$ <eq-averaged-residual>
The second identity uses $b(X_n,X_n,X_n)=0$. At startup $beta_n zeta_n=1$.
At the later steps the average of the exact scalar differs from its
midpoint value, giving
$ beta_n zeta_n=cosh(tau_n/(2T)), quad n>=3. $ <eq-scalar-factor>

#statement([Lemma], title: [Localized residual bounds])[
  For $tau<=min(1,T)$ put $rho_n^2=norm(R_(bold(v))^n)_(-1,h)^2+abs(R_S^n)^2$. Then
  $
    rho_n<=C quad (n=1,2), quad
    rho_n<=C tau_n^2 sigma(t_(n-2))^(-2) quad (n>=3),
  $ <eq-residual-point>
  and for each $1<=m<=N$,
  $
    sum_(n=1)^m tau_n rho_n^2 <= C tau^4 sigma(t_m)^(4alpha-3).
  $ <eq-residual-local-sum>
] <lem-residual>
#proof[
  At startup every term in @eq-averaged-residual is bounded in its
  indicated norm by @lem-smoothing, @eq-B111 and $norm(A_h w)_(-1,h)=norm(w)_1$.
  This uses no time derivative at zero.

  For $n>=3$ let $c=overline(t)_n$ and $J=[t_(n-2),t_n]$.
  The endpoint average, the extrapolate and $I_n$ each reproduce
  $w(c)$ for affine functions of time. For any of these three operations $P$,
  Taylor's formula with integral remainder gives
  $
    norm(P w-w(c))<=C tau_n^2 sup_(t in J) norm(w''(t)).
  $ <eq-affine-remainder>
  Indeed, apply $P$ to $integral_c^t (t-r)w''(r) dif r$.
  Its coefficients have bounded absolute sum (or total mass) and
  $abs(t-c)<=C tau_n$ on $J$ by the step ratios. The argument holds
  in any of the norms used below.

  With $a=sigma(t_(n-2))$, @lem-smoothing bounds
  $norm(u'')_1<=C a^(-2)$ on $J$. The same weight holds for the force,
  $
    norm(F'')_(-1,h)<=C(norm(u'')_1 norm(u)_1+norm(u')_1^2)<=C a^(-2),
  $
  by bilinearity and @eq-B111. Thus $q_n,X_n,I_n u$ are each within
  $C tau_n^2 a^(-2)$ of $u(c)$ in $H^1$, and $I_n F$ is within the same
  distance of $F(c)$ in the dual norm. Expanding
  $B_h (X_n,X_n)-F(c)$ and using the bounded $H^1$ norms gives the same
  estimate. Finally, $abs(beta_n zeta_n-1)+abs(zeta_n-I_n s)<=C tau_n^2$
  by @eq-scalar-factor and smoothness of $s$. Substitution into
  @eq-averaged-residual proves @eq-residual-point.

  *Summing without an endpoint logarithm.* Put $p=4alpha-3 in [0,1)$.
  In the integral remainder used for @eq-affine-remainder, apply
  Cauchy–Schwarz before taking the maximum over $t in J$. This bounds
  the squared error by $C tau_n^3 integral_J norm(w''(s))^2 dif s$.
  The same substitutions for $u,F,s$ give
  $
    rho_n^2<=C tau_n^3 integral_J H(r) dif r, quad
    H(r)=1+norm(u''(r))_1^2+norm(u'(r))_1^4.
  $
  The appendix gives $integral_0^T r^3 H(r) dif r<=C$. Indeed, use
  @eq-app-eta-L2 and bound $r^3 norm(u')_1^4$ by
  $(sup_s s^2 norm(u'(s))_1^2) r norm(u')_1^2$ in
  @eq-app-y-L2 and @eq-app-y-H1. For $n<=m$ and $r in J$, grading and
  node comparability give $tau_n^4<=C tau^4 r^3 sigma(t_m)^p$.
  Each time belongs to at most two patches except at the nodes. Thus
  $
    sum_(n=3)^m tau_n rho_n^2
    <=C tau^4 sigma(t_m)^p integral_0^(t_m) r^3 H(r) dif r
    <=C tau^4 sigma(t_m)^p.
  $ <eq-residual-integral>
  The two startup contributions are at most $C delta$. For $tau<=1$,
  $delta asymp tau^4 delta^p<=C tau^4 sigma(t_m)^p$ since
  $kappa(1-p)=4$. This also covers $m=1,2$.
]

At $m=N$ this gives
$ sum_(n=1)^N tau_n rho_n^2<=C tau^4. $ <eq-residual-sum>
The pointwise estimate also gives the unweighted bound
$ sum_(n=3)^N rho_n<=C tau integral_(t_2)^T sigma(t)^(alpha-2) dif t
  <=C tau(1+delta^(alpha-1))<=C, $
using $delta^(1-alpha) asymp tau$.

= The joint velocity–scalar error estimate <sec-error>

== Error identity and cancellation

With the notation of @tab-error-notation, set
$
  d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n).
$ <eq-nonlinear-difference>
Subtracting the numerical equations from the exact residual equations gives
$
  & overline(partial)_tau bold(e)_(bold(v))^n+A_h bold(e)_(bold(v))^(n,*) \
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
  & quad +2tau_n norm(bold(e)_(bold(v))^(n,*))_1^2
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
    +tau_n norm(bold(e)_(bold(v))^(n,*))_1^2+frac(tau_n, T) abs(e_S^(n,*))^2 \
  & quad <=C tau_n lr((rho_n^2+norm(D_n)_(-1,h)^2)).
$ <eq-joint-inequality>
The constant depends on the final time $T$, but not on the numerical
velocity. This identity is the reason to estimate the two errors jointly.

== The two startup errors

At the first step $d_1=0$ and $D_1=0$. Hence
$ cal(E)^1+delta norm(bold(e)_(bold(v))^1)_1^2+frac(delta, T) abs(e_S^1)^2<=C delta. $
It follows both that $cal(E)^1<=C delta$ and that $norm(bold(e)_(bold(v))^1)_1<=C$.
Consequently $norm(bold(v)_h^1)_1<=C$.
At the second step,
$ D_2=B_h (bold(e)_(bold(v))^1,bold(v)_h (t_1))+B_h (bold(v)_h^1,bold(e)_(bold(v))^1), $
so @eq-B111 gives $norm(D_2)_(-1,h)<=C$ without an inverse estimate.
Summing @eq-joint-inequality for the first two steps therefore yields
$
  cal(E)^1+cal(E)^2
  +sum_(n=1)^2 tau_n (norm(bold(e)_(bold(v))^n)_1^2+frac(1, T) abs(e_S^n)^2)
  <=C delta<=C tau^4.
$ <eq-startup-errors>
The individual $L^2$ error is controlled here by $C delta^(1/2)$.
An $O(delta)$ error bound is neither used nor needed.

== A localized energy estimate

For brevity let $e_j=bold(e)_(bold(v))^j$, $overline(e)_j=(e_j+e_(j-1))/2$,
$p=4alpha-3$ and $mu=p/2$. Recall the cumulative dissipation @uc-dissipation.
We use the following observation for both divergence regimes. If
$
  norm(D_n)_(-1,h)^2<=a_n (cal(E)^(n-1)+cal(E)^(n-2))+b_n,
  quad 3<=n<=m,
$ <eq-D-majorant>
with $a_n,b_n>=0$, then for $2<=j<=m$,
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j
  <=C exp(C sum_(n=3)^j tau_n a_n)
    lr((tau^4 sigma(t_j)^p+sum_(n=3)^j tau_n b_n)).
$ <eq-prefix-energy>
Indeed, take $Z_j=max_(0<=i<=j) (cal(E)^i+cal(D)_i)$ with $cal(D)_0=0$.
Adding the past dissipation to @eq-joint-inequality gives
$
  Z_j<=(1+C tau_j a_j) Z_(j-1)+C tau_j (rho_j^2+b_j)
  quad (3<=j<=m).
$
Iterate this estimate, use $1+x<=exp(x)$, $Z_2<=C delta$ from
@eq-startup-errors and @eq-residual-local-sum, and bound the left side
of @eq-prefix-energy by $2 Z_j$. The coefficients multiply only past errors.

For $n>=3$, bilinearity gives
$
  D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n).
$ <eq-D-split>
By @lem-smoothing, @eq-discrete-GN and the bounded step ratios,
$
  norm(X_n)_1<=C, quad M(X_n)<=C sigma(t_(n-2))^(-1/4), \
  norm(d_n)^2<=C (cal(E)^(n-1)+cal(E)^(n-2)),
$ <eq-X-d>
where $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$.
The first two terms in @eq-D-split are covered by @eq-B-linear.
To treat the last term, suppose for the moment that
$
  norm(B_h (d_n,d_n))_(-1,h)<=tau^2, quad 3<=n<=m.
$ <eq-quadratic-induction>
This assumption is empty for $m=2$. Then @eq-D-majorant holds with
$a_n=C sigma(t_(n-2))^(-1/2)$ and $b_n=2 tau^4$. Since
$
  sum_(n=3)^N tau_n sigma(t_(n-2))^(-1/2)
  <=C integral_0^T sigma(t)^(-1/2) dif t<=C
$ <eq-integrable-coefficient>
and $t_j<=C_T sigma(t_j)^p$, @eq-prefix-energy yields
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j<=C tau^4 sigma(t_j)^p,
  quad 1<=j<=m.
$ <eq-localized-induction>
The first step follows from @eq-startup-errors. This bound has a constant
independent of $m$ and of both discretization parameters.

== From midpoint dissipation to nodal errors <sec-nodal-closure>

#proof[
  To prove @thm-original we first derive a consequence of the prefix
  bound @eq-localized-induction. We then establish that bound by two
  arguments, according to the divergence constraint.
  Let $tau<=min(1,T)$. Since $tau$ is the largest step, both startup
  nodes lie in $[0,2tau]$.

  *Summing the midpoint errors.* For $s>=t_2$ consider
  $I_s={n:3<=n<=m, s<t_n<=2s}$. On a nonempty such block,
  $tau_n>=c tau s^alpha$ and $sum_(n in I_s) tau_n<=2s$.
  Applying @eq-localized-induction at the last index in the block gives
  $
    sum_(n in I_s) tau_n norm(overline(e)_n)_1^2<=C tau^4 s^p, quad
    sum_(n in I_s) tau_n^(-1)<=C tau^(-2)s^(1-2alpha).
  $
  Cauchy–Schwarz now gives
  $
    sum_(n in I_s) norm(overline(e)_n)_1<=C tau s^((p+1-2alpha)/2)
      =C tau s^(alpha-1).
  $
  Sum over $I_s,I_(2s),I_(4s),dots$. Since $alpha<1$, the geometric
  series converges and
  $
    sum_(3<=n<=m, t_n>s) norm(overline(e)_n)_1<=C tau s^(alpha-1).
  $ <eq-midpoint-tail>
  At $s=t_2$ the right side is bounded because $delta^(1-alpha) asymp tau$.
  Starting with $norm(e_2)_1<=C$ from @eq-startup-errors and using
  $e_j=2 overline(e)_j-e_(j-1)$, we obtain $max_(0<=j<=m)norm(e_j)_1<=C$.

  *Exactly divergence-free spaces, including the endpoint.* Suppose
  $norm(e_i)_1<=K$ for $i<m$. Exact divergence freedom gives
  $norm(B_h (d_n,d_n))_(-1,h)<=norm(d_n)_(L^4)^2<=C norm(d_n) norm(d_n)_1$.
  Hence @eq-D-majorant holds up to $m$ with $b_n=0$ and
  $a_n=C(sigma(t_(n-2))^(-1/2)+K^2)$. By @eq-prefix-energy the bound
  @eq-localized-induction holds with coefficient $C exp(C K^2 t_j)$,
  where $C$ is independent of $K$ and of the grids.
  For $K>=1$ put $s_0=min(T,K^(-2))$. Up to $s_0$ the coefficient is
  bounded independently of $K$. The preceding midpoint argument on
  this prefix, including startup, gives $norm(e_j)_1<=C_*$ there.
  Fix $K>2C_*+1$, then choose $tau$ small enough that $t_2<=s_0$.
  Beyond $s_0$ the same argument on the full prefix through $m$ gives
  $2 sum_(3<=n<=m,t_n>s_0) norm(overline(e)_n)_1<=C_K tau s_0^(alpha-1)$.
  This is less than $K/2$ for small $tau$. The recurrence for $e_j$
  now yields $norm(e_m)_1<=K$, closing induction from @eq-startup-errors.
  This proves @eq-localized-induction through $N$ even when $p=0$.

  *Weakly divergence-free spaces.* Here $alpha>3/4$. Assuming
  @eq-quadratic-induction through $m$ gives @eq-localized-induction.
  For each $j<=m$, take the last index
  $ell<=j$ with $t_ell<=2tau$. Write
  $
    e_j=u_j+w_j, quad u_j=(-1)^(j-ell)e_ell, quad
    w_j=2 sum_(i=ell+1)^j (-1)^(j-i)overline(e)_i.
  $ <eq-node-split>
  When $t_j<=2tau$, $w_j=0$. Otherwise $ell>=2$, so the alternating sum
  uses only Crank–Nicolson averages. By @eq-localized-induction and
  @eq-midpoint-tail at $s=2tau$,
  $
    norm(u_j)<=C tau^(2+mu), & quad norm(u_j)_1<=C, \
    norm(w_j)<=C tau^2, & quad norm(w_j)_1<=C tau^alpha.
  $ <eq-two-errors>
  Here the $L^2$ estimate for $w_j$ follows from $w_j=e_j-u_j$.
  Thus the part that may oscillate with alternating signs is small in
  $L^2$, while the remaining part is small also in $H^1$.

  *The quadratic term.* If $m<N$, extrapolate @eq-node-split at
  $m+1$ to get $d_(m+1)=a+b$, where $a$ and $b$ obey the respective
  bounds in @eq-two-errors by the bounded extrapolation coefficients.
  Apply @eq-B-product with $a$ in the $L^r$ norm to all three terms
  containing $a$, including $B_h (b,a)$. Apply it with both arguments
  equal to $b$ for the last term. For $epsilon=mu/4$ this gives
  $
    norm(B_h (a+b,a+b))_(-1,h)
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon
       (norm(a)_1+norm(b)_1) \
    & quad +C_epsilon norm(b)^(1-epsilon)norm(b)_1^(1+epsilon) \
    & <=C_epsilon lr((tau^((2+mu)(1-epsilon))
         +tau^(2(1-epsilon)+alpha(1+epsilon)))).
  $ <eq-quadratic-improvement>
  Both exponents exceed two. Their excesses are $mu(2-mu)/4$ and
  $alpha-(2-alpha)mu/4$, respectively, positive since $0<mu<1/2$
  and $alpha>3/4$. Choose $tau_0$ so that the right side is at most
  $tau^2$ for all $tau<=tau_0$. The constants were obtained with the
  fixed coefficient one in @eq-quadratic-induction, so this choice is
  independent of $h$ and $m$. Starting at $m=2$ proves the induction
  through $N$. No pointwise divergence identity was used.

  *Conclusion.* We have proved @uc-local-error and the uniform $H^1$
  bound on $e_j$. Add the semidiscrete bound and use the bounded step
  ratios to obtain @uc-nodal-stability. The triangle inequality and
  @lem-spatial give @uc-total-error. Finally, $Y_n,Q_n$ are uniformly
  bounded in $H^1$ and $abs(Sigma_n)<=C$ by @prop-energy. In either type
  of step, the equations and @eq-B111 give
  $
    norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
    & <=norm(Q_n)_1+C norm(Y_n)_1^2<=C, \
    abs(overline(partial)_tau S_h^n)
    & <=abs(Sigma_n)/T+C norm(Y_n)_1^2 norm(Q_n)_1<=C.
  $
  This proves @uc-time-stability and, by summing the squares with weights
  $tau_n$, the corresponding time-integrated bounds.
]

== Error bounds in terms of the numerical history <sec-history-error>

For a fixed run we can also estimate the error in terms of the numerical
history, without the small time-step threshold of @thm-original.
Use $M$ from @eq-X-d and define
$
  Lambda_h=sum_(n=3)^N tau_n norm(Y_n)_1^2, quad
  Gamma_h=sum_(n=3)^N tau_n M(Y_n)^2.
$ <hist-history>
The first quantity is uniformly bounded by @uc-nodal-stability for
sufficiently small steps. The second monitors stronger spatial norms.

#statement([Theorem], title: [Error estimate controlled by the numerical history])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$, the initialization
  in @sec-scheme, and the mesh assumptions @eq-alpha–@eq-grading with the
  stated ratio bounds. For $0<tau<=min(1,T)$ take either of the following histories,
  $
    cal(R)_h=cases(
      Lambda_h & "when " dot(bold(X))_h subset dot(bold(X)),
      Gamma_h & "for any of the stated conforming mixed spaces".
    )
  $ <hist-R>
  With the dissipation of @uc-dissipation, there are constants $C_0,C_1>0$, independent of $h$, $tau$, $N$, and the
  numerical history, such that
  $
    max_(0<=n<=N) cal(E)^n+cal(D)_N
    <=C_0 exp(C_1 cal(R)_h)tau^4.
  $ <hist-error-bound>
  Consequently, for $1<=n<=N$,
  $
    & norm(bold(v)(t_n)-bold(v)_h^n)
      <=C_0 h^2 sigma(t_n)^(-1/2)+C_0 exp(C_1 cal(R)_h)tau^2, \
    & abs(exp(-t_n/T)-S_h^n)
      <=C_0 exp(C_1 cal(R)_h)tau^2.
  $ <hist-total-error>
  The constants may depend on the fixed data, $T$, the domain,
  the spatial approximation constants, the grading constants, and the ratio
  bound. No relation between $tau$ and $h$ is imposed. There is also no
  smallness requirement on an individual history coefficient or on $cal(R)_h$.
  In particular, a uniform bound $cal(R)_h<=K$ gives a uniform second-order temporal
  error estimate, with a constant depending on $K$.
] <thm-history-error>

#proof[
  For the $Gamma_h$ choice, use $D_n=B_h (d_n,X_n)+B_h (Y_n,d_n)$.
  The separate pairing estimates from @eq-B-linear give
  $
    norm(D_n)_(-1,h)<=C(M(X_n)+M(Y_n))norm(d_n).
  $
  For the $Lambda_h$ choice, use @eq-D-split. Exact divergence freedom
  and the two-dimensional Ladyzhenskaya inequality give
  $
    norm(B_h (d_n,d_n))_(-1,h)<=norm(d_n)_(L^4)^2
    <=C norm(d_n) norm(d_n)_1<=C norm(d_n)(1+norm(Y_n)_1).
  $
  Thus @eq-X-d gives @eq-D-majorant in both cases with $b_n=0$ and
  $
    a_n=C(sigma(t_(n-2))^(-1/2)+omega_n), quad
    omega_n=cases(
      norm(Y_n)_1^2 & "for " Lambda_h,
      M(Y_n)^2 & "for " Gamma_h.
    )
  $
  By @eq-integrable-coefficient, $sum_(n=3)^N tau_n a_n<=C(1+cal(R)_h)$.
  Apply @eq-prefix-energy at $j=N$ to prove @hist-error-bound. Taking
  square roots and applying @lem-spatial proves @hist-total-error.
]

The energy identity and the history criterion involve different temporal
combinations. Indeed, the definitions give the exact identity
$
  tilde(bold(v))_h^n-overline(bold(v))_h^n
  =tau_n/2 lr((overline(partial)_tau bold(v)_h^(n-1)-overline(partial)_tau bold(v)_h^n)), quad n>=3.
$ <hist-average-extrapolation>
The joint energy controls the midpoint values. The proof in
@sec-nodal-closure obtains the nodal bound by summing the localized
midpoint errors. The next estimate uses the full numerical history,
including startup.

#block(breakable: false)[
  #statement([Proposition], title: [Strong stability under a full numerical-history bound])[
    We use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$, and define
    $ hat(Gamma)_h=sum_(n=1)^N tau_n M(Y_n)^2. $ <hist-full-Gamma>
    Under the same spatial and temporal assumptions, the solution satisfies
    $
      & max_(0<=n<=N) (norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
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
    H_n-H_(n-1)+J_(1,n)+tau_n norm(A_h Q_n)^2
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
  Multiply by $tau_n$ and sum. Using @hist-full-load-sum and
  @hist-Stokes-sum together with $sum_n tau_n=T$ proves the time-difference
  part of @hist-strong-bound. The scalar nodal bound follows from
  @prop-energy. Since $Q_n=bold(v)_h^n$ at startup and $Q_n=overline(bold(v))_h^n$ afterwards,
  the Stokes sum has exactly the form displayed in the proposition.
]

The history $Gamma_h$ starts at step three. To estimate the full Stokes
sum it remains to examine the two startup loads.

= Strong stability of the numerical solution <sec-strong>

#proof[
  We prove @thm-main. Write $V_n=bold(v)_h^n$, $U_n=bold(v)_h (t_n)$,
  $e_n=U_n-V_n$, and $G_n=B_h (Y_n,Y_n)$. By @thm-original and the ratio
  bounds, $norm(Y_n)_1<=C$ for every step. By @prop-energy,
  $abs(beta_n Sigma_n)<=C$.

  *Spectral bands.* For $lambda=2^k/delta$, $k in ZZ$, let $P_lambda$
  be the orthogonal spectral projector of $A_h$ onto $[lambda,2lambda)$.
  The maximum-norm estimate in @eq-discrete-GN gives
  $
    norm(P_lambda z)_(L^infinity)
    <=C sqrt(lambda) norm(P_lambda z)<=C norm(P_lambda z)_1.
  $ <eq-band-agmon>
  We sum estimates that decrease geometrically on either side of the
  frequency $1/delta$.

  *Low frequencies.* Let $lambda delta<=1$ and set $s=2/lambda>=t_2$.
  In @eq-node-split choose $ell$ to be the last index through $j$ with
  $t_ell<=s$, replacing the fixed cutoff $2tau$. The first term has
  $L^2$ norm at most $C tau^2 s^mu$ by @uc-local-error, with
  $mu=2alpha-3/2$. The second has $H^1$ seminorm at most
  $C tau s^(alpha-1)$ by @eq-midpoint-tail, and vanishes if $s>=t_j$.
  Applying the two bounds of @eq-band-agmon separately yields
  $
    norm(P_lambda e_j)_(L^infinity)
    & <=C (sqrt(lambda) tau^2 s^mu + tau s^(alpha-1)) \
    & <=C ((lambda delta)^(2(1-alpha))+(lambda delta)^(1-alpha)).
  $ <eq-band-low>
  Here $tau asymp delta^(1-alpha)$. Both powers are positive.

  *High frequencies.* Suppose $lambda delta>1$. For $j>=1$,
  @lem-smoothing and @eq-band-agmon give
  $
    norm(P_lambda U_j)_(L^infinity)
    <= C lambda^(-1/2) norm(A_h U_j)<=C (lambda delta)^(-1/2).
  $
  For any unit $L^2$ vector $z$ in this band, Ladyzhenskaya's inequality
  gives $norm(z)_(L^4)<=C lambda^(1/4)$. Using the divergence correction
  in @eq-trilinear, we obtain
  $
    abs((G_n,z))<=C norm(Y_n)_(L^4) norm(Y_n)_1 norm(z)_(L^4)
    <=C lambda^(1/4).
  $
  Thus $norm(P_lambda G_n)<=C lambda^(1/4)$, including at startup.
  With $theta_n=1$ for $n<=2$ and $theta_n=1/2$ otherwise, put
  $L_n=I+theta_n tau_n A_h$. The endpoint recursion is
  $
    V_n=L_n^(-1)(I-(1-theta_n) tau_n A_h)V_(n-1)
       -tau_n beta_n Sigma_n L_n^(-1) G_n.
  $
  The homogeneous multiplier has modulus at most one, and at step one
  it is bounded on the band by $(1+delta lambda)^(-1)$.
  Also $tau_n norm(L_n^(-1) P_lambda)<=2/(lambda)$.
  Since $norm(V_0)_1<=C$, iteration and @eq-band-agmon give
  $
    norm(P_lambda V_j)_(L^infinity)
    <= C ((delta lambda)^(-1)+N lambda^(-1/4)).
  $ <eq-band-high>
  Grading gives $N-2<=C tau^(-1) sum_(n=3)^N tau_n t_n^(-alpha)
  <=C tau^(-1) integral_0^T t^(-alpha) dif t$. Hence
  $N delta^(1/4)<=C$ because $kappa>=4$. The high bands are summable
  uniformly as well. Adding the two ranges proves $norm(e_j)_(L^infinity)<=C$.
  The second assertion of @eq-main-nodes follows from @lem-smoothing
  and @eq-discrete-GN applied to $U_j$.

  *The first load.* By @hist-strong-load and @eq-main-nodes,
  $delta norm(G_2)^2<=C delta^(1/2)$, and for $n>=3$ the two
  extrapolated nodes give $norm(G_n)^2<=C sigma(t_(n-2))^(-1/2)$.
  Thus @eq-integrable-coefficient yields
  $
    sum_(n=1)^N tau_n norm(G_n)^2<=I_h+C.
  $
  Summing the first inequality of @hist-H1-recurrence and using
  @hist-velocity-time and @hist-time-differences proves the upper bound
  in @eq-initial-criterion. Conversely @uc-time-stability gives
  $abs(S_h^1-1)<=C delta$, so $beta_1 S_h^1>=1/2$ for sufficiently
  small $tau$. The first velocity equation gives
  $
    I_h<=C delta (norm(overline(partial)_tau V_1)^2+norm(A_h V_1)^2)
    <=C cal(S)_N.
  $
  Finally Poincaré's inequality and @eq-inverse place the spectrum in
  $[c,C h^(-2)]$, which meets at most $C(1+abs(ln h))$ bands.
  Summing @eq-band-agmon by Cauchy–Schwarz and using energy orthogonality
  yields $norm(V_0)_(L^infinity)^2<=C(1+abs(ln h))norm(V_0)_1^2$.
  Apply @eq-Ph-stable and @hist-strong-load to obtain the asserted
  sufficient mesh condition.
]

= Body forces and initial singularities <sec-force>

For the body force in @eq-pde let $F_n$ be its time average restricted
to the discrete velocity kernel,
$
  (F_n,z_h)=frac(1,tau_n) integral_(t_(n-1))^(t_n)
    lr(⟨f(t),z_h⟩) dif t, quad z_h in dot(bold(X))_h.
$ <eq-force-average>
The Riesz representative exists on each fixed mesh even for a dual load.
Use $F_n$ on the right of the momentum equation in @eq-startup and
@eq-CN. Keep the scalar equation unchanged. In @eq-elimination replace
only the first solve by
$
  a=L_n^(-1)(bold(v)_h^(n-1)+theta tau_n F_n).
$ <eq-force-solve>
The denominator is unchanged. Uniqueness follows by subtraction as
before, and both equations use the same velocity stage $Q_n$.

== Stability at energy regularity

#statement([Proposition], title: [Work identity and energy bound])[
  For arbitrary positive steps and $f=f_0+f_1$ with
  $f_0$ a finite $L^2 (Omega)^2$-valued measure on $(0,T]$ and
  $f_1 in L^2 (0,T;bold(X)')$, the right-hand sides of
  @eq-energy-BE and @eq-energy-CN become $2tau_n (F_n,Q_n)$.
  In @eq-force-average the first part contributes
  $f_0 ((t_(n-1),t_n])/tau_n$ before projection. Write $abs(f_0)$
  for its total variation measure.
  With $J_n^V$ denoting the two squared jumps in @eq-energy-BE and
  zero on CN steps,
  $
    & max_(0<=j<=m) E^j+
      sum_(n=1)^m lr((J_n^V+tau_n norm(Q_n)_1^2+
        (2tau_n)/T abs(Sigma_n)^2)) \
    & quad <=C lr((E^0+abs(f_0)((0,t_m])^2
                  +norm(f_1)_(L^2 (0,t_m;bold(X)'))^2)).
  $ <eq-forced-stability>
  One may take the infimum over all such decompositions. This includes
  integrable mass loads and impulses at arbitrary positive times.
] <prop-force>

#proof[
  The cancellation in @prop-energy leaves exactly the work term.
  Put $M=max_(0<=j<=m) sqrt(E^j)$. Since $norm(Q_n)<=M$, the first
  part contributes at most $2 M abs(f_0)((0,t_m])$ on every prefix.
  Young's inequality absorbs the second part into half the velocity
  dissipation and the squared $L^2$ dual norm by Jensen's inequality.
  First sum up to an index attaining $M$, absorb $M^2/2$, and then
  sum through $m$. The argument also covers nonmonotone step sizes.
]

#statement([Proposition], title: [Two-sided strong estimate for arbitrary loads])[
  For any prescribed sequence of discrete loads write $V_n=bold(v)_h^n$,
  $G_n=B_h (Y_n,Y_n)$ and $D_n^S=overline(partial)_tau S_h^n$. Define
  $
    cal(W)_m=sum_(n=1)^m tau_n lr((norm(F_n-beta_n Sigma_n G_n)^2+abs(D_n^S)^2)).
  $
  With $cal(S)_m$ denoting the sum in @eq-main-strong through $m$,
  $
    & cal(S)_m+norm(V_m)_1^2+sum_(n=1)^(min(2,m)) norm(V_n-V_(n-1))_1^2
      =norm(V_0)_1^2+cal(W)_m, \
    & 1/2 cal(W)_m<=cal(S)_m<=norm(V_0)_1^2+cal(W)_m.
  $ <eq-effective-load>
  These estimates hold on every positive grid, including for dual loads
  whose mass representatives need not be uniformly bounded.
] <prop-effective-load>

#proof[
  Square the momentum equation
  $F_n-beta_n Sigma_n G_n=overline(partial)_tau V_n+A_h Q_n$.
  After multiplication by $tau_n$ the cross term is
  $norm(V_n)_1^2-norm(V_(n-1))_1^2+(2theta_n-1)norm(V_n-V_(n-1))_1^2$,
  where $theta_n=1$ at startup and $1/2$ thereafter. Add the scalar
  square and sum. The lower bound follows by bounding the squared
  norm of the sum by twice the sum of squared norms.
]

== A temporal criterion for weak loads

#statement([Proposition], title: [Second order from the Galerkin trajectory])[
  Let $f in L^1 (0,T;bold(X)')$ and take the spaces, initial data and
  grids of @thm-original. Suppose the forced semidiscrete solutions
  $U$ are locally in $H^2 ((0,T];bold(X))$ and satisfy, uniformly in $h$,
  $
    & sup_(0<t<=T) (norm(U(t))_1+t^(1/4) M(U(t))) \
    & quad +integral_0^T t^3 (norm(U''(t))_1^2+norm(U'(t))_1^4) dif t <= C,
  $ <eq-force-trajectory>
  with $M$ as in @eq-X-d. Then @uc-nodal-stability and @uc-local-error
  hold for sufficiently small $tau$ independent of $h$. In particular
  both the velocity relative to $U$ and the scalar converge with order two.
] <prop-force-trajectory>

#proof[
  Exact averaging cancels the load in @eq-averaged-residual. The bounded
  energy norm controls both startup defects. On the remaining patches
  use the integral remainder in @eq-residual-integral, valid by absolute
  continuity of the first derivatives there. The bound on $M$ gives
  @eq-X-d. These are all the estimates on $U$ needed for @eq-D-majorant
  and the two inductions of @sec-nodal-closure. The scalar is bounded
  directly by @uc-local-error and $abs(S_h (t_n))<=1$.
]

== Second order under weighted regularity

Time and space regularity of the force can compensate for one another.
Write $H=L^2 (Omega)^2$ in this section. Assume $f in L^2 (0,T;H)$ and
distributional splittings $f'=a+b$ and $a'=c+d$ on $(0,T)$ such that
$
  & integral_0^T t^2 (norm(a)^2+norm(b)^2) dif t \
  & quad +integral_0^T t^3 (norm(c)_(bold(X)')^2+norm(b)_1^2+t norm(d)^2) dif t
  < infinity, quad b(t) in dot(bold(X)) quad "a.e."
$ <eq-force-class>
Only $b$ must be solenoidal. Its time derivative is never used.
In particular, one can take $b=f'$ if $t f' in L^2 (0,T;H)$ and
$t^(3/2) f' in L^2 (0,T;dot(bold(X)))$. Another simple sufficient
condition, with no spatial derivatives or divergence constraint, is
$
  f, quad t f', quad t^2 f'' in L^2 (0,T;H).
$
For example, $f(t)=t^(-q)g$ for arbitrary $g in H$
and $0<q<1/2$ is covered by $a=f'$, $d=f''$, $b=c=0$. All three
nonzero squared integrands are then proportional to $t^(-2q)$.
Even $t^(-1/2) (1+ln(T/t))^(-r) g$ is allowed for $r>1/2$.
No value of $f$ at the initial time is prescribed.

#statement([Theorem], title: [Forced convergence and strong stability])[
  Under @eq-force-average, @eq-force-class and all the hypotheses
  of @thm-original on data, spaces and grids, the conclusions @uc-nodal-stability,
  @uc-local-error, @uc-total-error and @eq-main-nodes hold without mesh
  coupling. In place of @uc-time-stability we have
  $
    max_n lr((norm(overline(partial)_tau bold(v)_h^n-F_n)_(-1,h)
                  +abs(overline(partial)_tau S_h^n)))<=C, \
    max_n sigma(t_n)^(1/2) norm(overline(partial)_tau bold(v)_h^n)_(-1,h)<=C.
  $ <eq-force-time>
  For the same $I_h$ and $cal(S)_N$ as in @thm-main,
  $
    I_h<=C lr((cal(S)_N+integral_0^delta norm(f(t))^2 dif t)), quad
    cal(S)_N<=C(1+I_h).
  $ <eq-force-criterion>
  Thus the necessary and sufficient first-load criterion still holds.
  The constants may also depend on the force norms above.
] <thm-forced>

#proof[
  *Weighted derivatives.* Put $U=bold(v)_h$, $y=U'$, $eta=y'$ and
  $A=A_h$. All derivatives below are taken on positive-time intervals.
  The equation is $y+A U+B_h (U,U)=bb(P)_h f$. The ordinary energy test
  bounds $sup_t norm(U)$ and $integral_0^T norm(U)_1^2 dif t$.
  Testing with $A U$ adds $C norm(f)^2$ to the right of
  @eq-app-H1-diff, after reducing the positive coefficient on the left.
  The same Gronwall argument and the equation give
  $
    sup_t norm(U)_1^2 + integral_0^T (norm(A U)^2+norm(y)^2) dif t <= C.
  $ <eq-force-base>
  This energy bound continues the finite-dimensional solution. Local
  existence follows from the integral equation with an integrable
  load and a locally Lipschitz polynomial vector field.

  Write $L_U z=B_h (U,z)+B_h (z,U)$. The first derivative satisfies
  $eta+A y+L_U y=bb(P)_h (a+b)$. Test with $A y$, use
  @eq-app-linear-strong and multiply by $t^2$. The terms involving
  $t norm(y)_1^2$ and $t^2 norm(y)_1^2$ are absorbed together by
  $
    t norm(y)_1^2=t(A y,y)<=epsilon t^2 norm(A y)^2+C_epsilon norm(y)^2.
  $
  This step avoids a separate assumption on $t^(1/2) f'$.
  Integration, followed by the differentiated equation, gives
  $
    sup_t t^2 norm(y)_1^2+
    integral_0^T t^2 (norm(A y)^2+norm(eta)^2) dif t<=C, quad
    integral_0^T t norm(y)_1^2 dif t<=C.
  $ <eq-force-y>
  For $z=y,f$, integration of $(t norm(z)^2)'$ gives
  $sup_t t norm(z)^2<=C$ from $z,t z' in L^2 (0,T;H)$.
  Absorption in the original equation now gives $t norm(A U)^2<=C$.

  *Removing the rough derivative.* Define $b_h=bb(P)_h b$ and
  $z=eta-b_h$. In distributions,
  $
    z'+A z+L_U z=c_h+bb(P)_h d-A b_h-L_U b_h-2 B_h (y,y),
  $ <eq-force-shift>
  where $c_h$ represents the restricted dual load.
  This equation involves no derivative of $b$. By @eq-Ph-stable,
  $norm(b_h)_1<=C norm(b)_1$. Except for $bb(P)_h d$, the right side has
  squared dual norm integrable with weight $t^3$ by @eq-B111,
  @eq-app-forcing-dual and @eq-force-y. Also
  $integral_0^T t^2 norm(z)^2 dif t<=C$.
  Test with $t^3 z$ and use @eq-app-linear-energy. The remaining term costs
  $
    2t^3 abs((d,z)) <= t^4 norm(d)^2+t^2 norm(z)^2.
  $
  Both the weight
  derivative and the lower-order term are controlled by this last integral.
  Adding $b_h$ back gives
  $
    sup_t t^3 norm(z)^2 + integral_0^T t^3 norm(eta)_1^2 dif t<=C.
  $ <eq-force-eta>
  For each fixed space these tests are justified by local absolute
  continuity of $U,y,z$ away from zero. All integrations starting at zero
  follow by taking lower endpoints decreasing to zero where the weighted
  boundary terms vanish. Such a sequence exists for a nonnegative term
  $H(t)$ whenever $integral_0^T H(t)/t dif t<infinity$. For the test with
  $t^2 A y$ use fixed-space norm equivalence and @eq-force-base before
  passing to the uniform estimate.

  *Spatial comparison.* The preceding bounds also hold in the Stokes
  eigenvector approximation, since its projection contracts the energy
  norm on solenoidal fields. The compactness argument of @lem-spatial
  applies with the fixed forcing term. In its notation take
  $g=f-u_t-(u dot nabla)u$. Then $norm(g(t))<=C t^(-1/2)$ and
  $
    integral_(t/2)^t norm(g'(s)) dif s <= C t^(-1/2).
  $
  Indeed $s g'$ is square integrable. For the convective derivative use
  $M(u)<=C t^(-1/4)$ and @eq-force-y. On compact positive-time intervals
  $u_t in H^1 (H)$, so $g$ is locally absolutely continuous in $H$.
  The last integral estimate is exactly what the integration by parts
  in @lem-spatial needs. The same spatial error bound follows.

  *Consistency and closure.* Apply @prop-force-trajectory. The quartic
  term is integrable since $t^3 norm(y)_1^4=(t^2 norm(y)_1^2)t norm(y)_1^2$
  and @eq-force-y bounds the first factor uniformly and the second in
  $L^1$. The other terms follow from @eq-force-eta, @eq-discrete-GN and
  the bound on $A U$. The two rate bounds in @eq-force-time follow from
  the equations, @prop-force and
  $norm(F_n)<=C tau_n^(-1) integral_(t_(n-1))^(t_n) t^(-1/2) dif t
  <=2 C t_n^(-1/2)$.

  *High frequencies and the first load.* The low-frequency proof of
  @eq-band-low is unchanged. The endpoint recurrence adds
  $tau_n L_n^(-1) F_n$. Since $2alpha>1$, grading gives
  $
    sum_(n=1)^N tau_n^(-1)
    <=2/delta+C tau^(-2) integral_(t_2)^T t^(-2alpha) dif t<=C/delta.
  $
  In the band $lambda delta>1$ the additional maximum-norm contribution
  is bounded, using @eq-band-agmon and Cauchy–Schwarz, by
  $
    C lambda^(-1/2) sum_(n=1)^N norm(F_n)
    <=C (lambda delta)^(-1/2) norm(f)_(L^2 (0,T;H)).
  $
  This is summable over the high bands. Jensen's inequality bounds
  $sum_n tau_n norm(F_n)^2$ by the squared force norm. As in @sec-strong,
  the positive-time maximum norm gives $sum_n tau_n norm(G_n)^2<=I_h+C$.
  The upper bound in @eq-effective-load now gives the upper bound
  in @eq-force-criterion. The scalar difference bound implies
  $beta_1 S_h^1>=1/2$ for sufficiently small steps. The first velocity
  equation gives $I_h<=8delta norm(F_1)^2+8 cal(W)_N$. Use @eq-effective-load
  and $delta norm(F_1)^2<=integral_0^delta norm(f)^2 dif t$ for the converse.
]

For an exactly divergence-free kernel both the continuous velocity and
the discrete velocity are insensitive to gradient loads. In this case
the force hypotheses in @thm-forced need hold only for a representative
modulo gradients. For a weakly divergence-free kernel the full load
is needed in the spatial comparison.

== Why energy regularity alone does not give second order

Fix a nonzero vector $z$ in one discrete kernel and an interior time
$s$. Use the graded grid on $[0,s]$ and append uniform steps on $[s,T]$
comparable to the largest graded step. This preserves @eq-grading.
Let $a(t)=(t-s)_+^r$ with $1/2<r<1$ and prescribe the fixed $L^2 (0,T;H)$ load
$
  f=a' z+a A_h z+a^2 B_h (z,z).
$
Then $U(t)=a(t)z$ is the exact Galerkin solution with zero initial value.
The numerical velocity vanishes up to $s$, so its first extrapolate
after $s$ vanishes as well. On that step of length $k$, direct integration
gives the endpoint error
$
  V-U(s+k)=(I+k A_h/2)^(-1)
    lr(( (1/(r+1)-1/2) k^(r+1) A_h z + k^(2r+1)/(2r+1) B_h (z,z) )).
$
After division by $k^(r+1)$ this tends to a nonzero multiple of $A_h z$.
Thus even at fixed spatial resolution, exact interval averaging and
square-integrability alone cannot ensure second-order nodal convergence.

= Pressure recovery and error estimates <sec-pressure>

We normalize all pressures to have zero spatial mean. The two startup
solves and the later midpoint solves produce one physical pressure per
interval. Its comparison value is the integral mean. In particular,
the analysis does not require a value of the pressure at $t=0$.
Sonner and Richter @SonnerRichter2020 study second-order midpoint
pressure estimates for the Crank–Nicolson time discretization.
Here both convective arguments are explicit and the pressure is
recovered from the full mixed system on the graded mesh.

== Recovery from the mixed equations

Write $k_n=tau_n$, $V_n=bold(v)_h^n$, $U(t)=bold(v)_h (t)$,
$u(t)=bold(v)(t)$ and $I_n$ for interval averaging. Use the original
weak load $ell_n=I_n f$, before restriction to the velocity kernel.
There is a unique $P^n in Q_h$ satisfying, for every $v in bold(X)_h$,
$
  (D_n V,v)+(nabla Q_n,nabla v)+beta_n Sigma_n b(Y_n,Y_n,v)
       -(P^n,nabla dot v)=lr(⟨ell_n,v⟩),
$ <eq-press-momentum>
where $D_n V=(V_n-V_(n-1))/k_n$ in this section. Indeed, the residual
without the pressure vanishes on $dot(bold(X))_h$. It therefore factors
through the $L^2$ projection of the divergence onto $Q_h$, which is
surjective by inf-sup stability. The Riesz representative of this
functional on $Q_h$ is $P^n$. This argument works for every positive
step and every weak load, including the interval masses in @prop-force.

To recover the pressure in the two-solve implementation, put
$c=theta_n k_n$, $r=beta_n Sigma_n$ and
$L(w,v)=(w,v)+c(nabla w,nabla v)$. For the stage set $lambda=c$,
and for the endpoint set $lambda=k_n$. Solve for $a,d$ in the discrete
kernel and $p_a,p_d in Q_h$ with the same matrix. For every
$v in bold(X)_h$ the two right-hand sides are specified by
$
  L(a,v)-(p_a,nabla dot v)
    &=(V_(n-1),v)-(lambda-c)(nabla V_(n-1),nabla v)
       +lambda lr(⟨ell_n,v⟩), \
  L(d,v)-(p_d,nabla dot v)&=b(Y_n,Y_n,v).
$ <eq-press-solves>
The projected loads $F_n,G_n$ in @eq-force-solve and @eq-elimination
represent these load functionals only on kernel tests. Using their
mass pairings on the full test space can discard the entire pressure
of a gradient force.

With $D_n V=(a-V_(n-1))/lambda-r d$ and $Q_n=V_(n-1)+c D_n V$, subtract
$lambda r$ times the second equation from the first and divide by
$lambda$. This gives @eq-press-momentum with
$
  P^n=p_a/lambda-r p_d.
$ <eq-press-unscale>
For the endpoint solve use $theta_n a+(1-theta_n)V_(n-1)$ in the
numerator pairing in @eq-elimination. A coupled stage solve returns
the single multiplier $c P^n$.

*Gradient loads.* Adding $nabla chi$ shifts the exact pressure by
$chi$ for a mean-zero potential. If $I_n chi in Q_h$ on every interval,
the pressure shifts by $I_n chi$ at each step and the discrete velocity
and scalar do not change. Under
@eq-original-divergence-inclusion this holds for arbitrary
$chi in L^1 (0,T;Q)$ with shift $Pi_Q I_n chi$, where $Pi_Q$ is the
orthogonal projection onto $Q_h$. Indeed the two shifts pair identically
with every discrete divergence. Thus the window error for this additional
load is exactly $(I-Pi_Q) integral_(t_l)^(t_m) chi(t) dif t$.
The same identity holds with interval masses for a finite $Q$-valued
measure. This decomposition concerns windows with grid endpoints.
For instance, an impulse with nonzero potential $chi_0 in Q_h$ inside
one step produces a pressure $chi_0/k_n$ on that step for zero background
data. Its contribution to the squared time norm is $norm(chi_0)^2/k_n$.
The exact primitive jumps, whereas the discrete primitive is continuous.
The estimates below for individual means and arbitrary observation
times retain their hypotheses on the full load.

== A bound on every time window

Use $e_n=u(t_n)-V_n$, $overline(p)_n=I_n p$, and define the remaining
momentum defect on the *full* test space by
$
  r_n (v) & =(nabla (I_n u-Q_n),nabla v) \
    & quad + I_n b(u,u,v)-beta_n Sigma_n b(Y_n,Y_n,v), \
  R_n & =sup_(v in bold(X)_h, v!=0) abs(r_n (v))/norm(v)_1, quad
  A_n=inf_(q in Q_h) norm(overline(p)_n-q).
$ <eq-press-defect>
The letters $A_n$ denote scalar approximation errors here, distinct
from the Stokes operator $A_h$. For a sequence $a$ put
$norm(a)_(k,l,m)^2=sum_(n=l+1)^m k_n norm(a_n)^2$ and
$norm(a)_k=norm(a)_(k,0,N)$. Subtraction gives
$
  (overline(p)_n-P^n,nabla dot v)=(D_n e,v)+r_n (v).
$ <eq-press-subtract>
This requires only the integrated momentum equations. In particular
it holds for a semidiscrete comparison with $u,p$ replaced by $U,p_h$,
where $p_h (t)$ is the mixed Galerkin pressure. In that case $A_n=0$.

#statement([Theorem], title: [Pressure on arbitrary windows])[
  For $0<=l<m<=N$, write
  $cal(P)_(l,m)=integral_(t_l)^(t_m) p(t) dif t-sum_(n=l+1)^m k_n P^n$.
  Then
  $
    norm(cal(P)_(l,m)) <= C lr((norm(e_m-e_l)
      +sqrt(t_m-t_l) norm(R+A)_(k,l,m))).
  $ <eq-press-window>
  Under @prop-force-trajectory the purely temporal estimate is
  $
    norm(integral_(t_l)^(t_m) p_h (t) dif t-sum_(n=l+1)^m k_n P^n)
    <= C tau^2 sigma(t_m)^(2alpha-3/2).
  $ <eq-press-temporal>
  Under @thm-original or @thm-forced with the full force, set
  $H_0=h$ and $H_j=min(h,h^2 sigma(t_j)^(-1/2))$ for $j>=1$.
  Then, with $mu=2alpha-3/2$,
  $
    norm(cal(P)_(l,m)) <= C lr((H_l+H_m+tau^2 sigma(t_m)^mu
      +sqrt(t_m-t_l) (h+norm(A)_(k,l,m)))).
  $ <eq-press-local>
  In particular, with the first-order pressure approximation of @sec-space
  for either pair,
  $
    max_(0<=l<m<=N) norm(cal(P)_(l,m))<=C(h+tau^2).
  $ <eq-press-cumulative>
  No mesh coupling or first-load condition is needed.
] <thm-press-window>

#proof[
  *Window argument.* Choose any $q_h in Q_h$. Summing @eq-press-subtract
  with weights $k_n$ and applying inf-sup to
  $q_h-sum_(n=l+1)^m k_n P^n$ bounds $norm(cal(P)_(l,m))$ by
  $
    C lr((norm(e_m-e_l)+sum_(n=l+1)^m k_n R_n+
      norm(integral_(t_l)^(t_m) p(t) dif t-q_h))).
  $
  This version needs only integrable quantities. Take $q_h$ to be
  the sum of the best approximants with weights $k_n$ and apply
  Cauchy–Schwarz to get @eq-press-window.

  *Temporal defects.* Denote the defect with $U$ by $r_n^t$ and
  its full dual norm by $R_n^t$. We claim
  $
    norm(R^t)_(k,0,m)<=C tau^2 sigma(t_m)^mu.
  $ <eq-press-temporal-defect>
  The integral remainder in @eq-residual-integral works on every
  $v in bold(X)_h$. Use the stiffness form in place of its mass
  representative, and the original trilinear form in place of $B_h$.
  The bound @eq-B111 for these pairings follows by the same Hölder
  estimate. The remaining stiffness difference is controlled by
  @uc-dissipation and @uc-local-error. The two convection differences are
  $beta_n zeta_n (b(X_n,X_n,v)-b(Y_n,Y_n,v))$ and
  $beta_n (zeta_n-Sigma_n)b(Y_n,Y_n,v)$. The latter is controlled by
  the scalar dissipation and the bounded predictor energy norm.
  For the former, @eq-B-linear and @eq-B-product were proved for
  unrestricted tests. In the exact case the diagonal estimate uses only
  the divergence of the predictor difference, never that of $v$.
  In the weak case @eq-quadratic-improvement also holds for unrestricted
  tests. Thus @eq-D-majorant, @eq-integrable-coefficient and
  @uc-local-error bound the squared sum by $C tau^4 sigma(t_m)^(2mu)$.
  At startup a bounded defect costs only $C delta$ in this squared sum.
  This proves @eq-press-temporal-defect and hence @eq-press-temporal.

  *Spatial defects.* The continuous and semidiscrete base estimates
  give $u_t,U' in L^2 (0,T;L^2)$ with uniform bounds. For $t<=h^2$,
  integrate these derivatives and use the initial projection error
  $norm(u(0)-U(0))<=C h$. For $t>h^2$ use @eq-spatial-error. Thus
  $norm(u(t_j)-U(t_j))<=C H_j$. We also have
  $
    integral_0^T norm(u-U)_1^2 dif t<=C h^2.
  $ <eq-press-spatial-energy>
  To see this, use $g,r,d$ from @lem-spatial, with
  $g=f-u_t-(u dot nabla)u in L^2 (0,T;L^2)$.
  Stokes approximation, best mass approximation and the inverse
  inequality give
  $norm(r)_1+norm(u-bb(P)_h u)_1<=C h norm(g)$.
  Testing the equation for $d$ by $d$ and using the two individual
  convection estimates in @eq-B-linear gives
  $
    dif/(dif t) norm(d)^2+norm(d)_1^2
      <=C h^2 norm(g)^2+C t^(-1/2)norm(u-U)^2.
  $
  Since $d(0)=0$ and $norm(u-U)<=C h$, integration proves
  @eq-press-spatial-energy. By Jensen's inequality and the bounded
  energy norms of $u,U$, the additional terms in $r_n-r_n^t$ cost
  at most $C h$ in the weighted square norm. Finally the continuous
  Stokes pressure for $g$ is $p$, so $norm(p)_(L^2 (0,T;H^1))<=C$.
  This gives $norm(A)_k<=C h$ when the pressure approximation is used.
  The triangle inequality and @eq-press-window complete the proof.
]

== Interval means without a bound on the first convective load

The kernel dual norm @eq-dual alone does not control the pressure
tests. We give a transfer argument that retains the boundary term.
Assume for this estimate that the mean-zero Neumann solution
$Delta phi=nabla dot v$, $partial_n phi=0$ satisfies
$norm(phi)_(H^2)<=C norm(v)_1$ for $v in bold(X)$.
This holds on convex polygons @GrisvardConvex.
Set $epsilon_h=0$ for an exactly divergence-free kernel.
For a weak kernel take
$
  epsilon_h=h^(-1) sup_(norm(phi)_(H^2)=1)
    inf_(q in Q_h) norm(phi-q)
$ <eq-press-epsilon>
over mean-zero Neumann potentials. Degree-one continuous pressure
approximation gives $epsilon_h<=C h$ by linear interpolation and
mean subtraction.

#statement([Theorem], title: [Mean pressure and velocity time differences])[
  Under @thm-original or @thm-forced with the full force,
  $
    sum_(n=1)^N k_n (norm(D_n V)^2+norm(P^n)^2)<=C.
  $ <eq-press-rate>
  This holds without the Neumann assumption. Under that assumption,
  with $B=h+tau^2+norm(A)_k$,
  $
    norm(overline(p)-P)_k^2<=C(B^2+B+h+epsilon_h^2).
  $ <eq-press-general>
  In particular, for $norm(A)_k<=C h$ and $epsilon_h<=C sqrt(h)$,
  $
    norm(overline(p)-P)_k<=C(sqrt(h)+tau).
  $ <eq-press-mean>
  All constants are independent of the first convective load $I_h$.
] <thm-press-mean>

#proof[
  *The first interval.* The first estimate in @eq-startup-errors
  and the integral of $U'$ give
  $
    delta norm(D_1 V)^2<=2/delta norm(V_1-U(delta))^2
       +2 integral_0^delta norm(U')^2 dif t<=C.
  $
  Sum the squared momentum identity in @prop-effective-load only
  from step two onwards. The initial energy seminorm is now
  $norm(V_1)_1<=C$. The loads with $n>=2$ have bounded weighted
  square sum by @sec-strong and @sec-force. This proves the velocity
  bound even when the first Stokes term in @eq-main-strong is large.
  Inf-sup in @eq-press-momentum gives
  $norm(P^n)<=C(1+norm(D_n V)+norm(ell_n)_(bold(X)'))$
  by the uniform energy norms of $Q_n,Y_n$ and the scalar bound.
  Jensen's inequality finishes @eq-press-rate.

  *From kernel tests to full tests.* On one interval let $d=D_n e$,
  $M=norm(I_n u_t)+norm(D_n V)$ and $a=R_n+C A_n$.
  Testing @eq-press-subtract in the discrete kernel gives
  $abs((d,w_h))<=a norm(w_h)_1$. Solve the continuous Dirichlet
  Stokes problem with load $d$ and velocity $z$. Testing by $z$,
  inserting $Pi_h z$ and applying @eq-fortin-approx give
  $
    Z=norm(z)_1<=C(a+h M), quad
    J^2=norm(partial_n z)_(L^2 (partial Omega))^2<=C Z M.
  $ <eq-press-trace>
  Indeed, $Z^2=(d,Pi_h z)+(d,z-Pi_h z)$, and the second estimate
  follows from the multiplicative trace inequality and Stokes regularity.

  For arbitrary $v in bold(X)_h$ use the Neumann potential above and put
  $w=v-nabla phi$. This field has zero divergence and zero normal trace,
  but its tangential trace need not vanish. Green's formula yields
  $
    (d,v)=(d,nabla phi)+(nabla z,nabla w)
      -integral_(partial Omega) partial_n z dot w dif s.
  $
  The pressure of the auxiliary Stokes problem drops out. The first
  term equals $(nabla dot D_n V,phi-q_h)$ for any $q_h in Q_h$, since
  $I_n u_t$ is solenoidal with zero normal trace. It vanishes in the
  exact case and is bounded by $C epsilon_h M norm(v)_1$ otherwise,
  using the inverse inequality only on $D_n V$. Consequently
  $
    abs((d,v))<=C(Z+J+epsilon_h M) norm(v)_1.
  $
  Inf-sup and @eq-press-subtract now imply
  $
    norm(overline(p)_n-P^n)^2<=C lr((a^2+a M+(h+h^2+epsilon_h^2)M^2)).
  $ <eq-press-one>
  By @eq-press-rate and Jensen's inequality, $sum_n k_n M_n^2<=C$.
  Also $norm(a)_k<=C B$ by the preceding proof. Weighted Cauchy–Schwarz
  gives @eq-press-general and @eq-press-mean.
]

*Fixed-space temporal order.* Under @prop-force-trajectory alone,
compare with the Galerkin pressure. Now $d=D_n (U-V)$ belongs to the
discrete kernel. Testing by $d$ gives $norm(d)<=C h^(-1) R_n^t$.
Full inf-sup therefore gives
$
  norm(I p_h-P)_k<=C h^(-1) tau^2,
$ <eq-press-fixed>
where $(I p_h)_n=I_n p_h$. Under the Neumann estimate and
$epsilon_h<=C h$, one can replace $h^(-1)$ by $h^(-1/2)$.
Indeed in @eq-press-trace take $M=norm(d)$ and $a=R_n^t$.
For the gradient pairing use $d$ itself, which satisfies the discrete
divergence tests. Then $Z<=C a$, $J<=C h^(-1/2) a$. These estimates
explain second order on fixed meshes. The uniform bounds above use
no restriction on the relative sizes of $h$ and $tau$.

== Comparison with the time-dependent pressure

Let $P_(h,tau)=P^n$ on $(t_(n-1),t_n]$. The next result allows
observation times that are independent of the grid.

#statement([Theorem], title: [Arbitrary intervals and point samples])[
Under the assumptions of @eq-press-cumulative and with the full load,
$
  sup_(0<=s<t<=T) norm(integral_s^t (p(r)-P_(h,tau) (r)) dif r)<=C(h+tau^2).
$ <eq-press-primitive>
In particular,
$
  norm(p-P_(h,tau))_(H^(-1) (0,T;Q))<=C(h+tau^2).
$ <eq-press-negative>
Under the assumptions of @eq-press-mean, take $c_n=t_n$ or
$c_n=(t_(n-1)+t_n)/2$. Then
$
  norm(sigma^(1-alpha) (p-P_(h,tau)))_(L^2 (0,T;Q))
  +norm((sigma(t_n)^(1-alpha) (p(c_n)-P^n))_n)_k<=C(sqrt(h)+tau).
$ <eq-press-weight>
] <thm-press-time>

#proof[
*Pressure regularity.* We have
$
  sup_(0<t<=T) t^(1/2) norm(p(t))_(H^1)
  +norm(t p')_(L^2 (0,T;H^1))<=C.
$
In fact $t p' in L^2 (0,T;H^1)$ since the continuous Stokes pressure
operator is bounded on the load $g$ and $t g' in L^2 (0,T;L^2)$.
The latter follows from the weighted derivative argument of
@sec-force, including when $f=0$. The first bound follows from
$norm(g(t))<=C t^(-1/2)$.

We also need an almost-everywhere bound in the weaker spatial norm,
$
  norm(p'(t))<=C t^(-3/2).
$ <eq-press-pt>
To see it, use the decomposition in @eq-force-class. In the continuous
limit of @eq-force-eta, $z=u_(t t)-b$ satisfies
$norm(z(t))<=C t^(-3/2)$ almost everywhere. Indeed, the spectral
projections of $b$ converge strongly in $L^2$ on compact positive-time
intervals, and the bound on the difference passes by weak-star compactness.
Thus in distributions
$
  g'=a-z-partial_t ((u dot nabla)u).
$
The rough component $b$ has canceled. Since $t^2 a' in L^2 (0,T;bold(X)')$,
integration from $t$ to $T$ gives
$
  norm(a(t))_(bold(X)')<=norm(a(T))_(bold(X)')+
  (integral_t^T r^(-4) dif r)^(1/2) norm(r^2 a')_(L^2 (0,T;bold(X)'))
  <=C t^(-3/2).
$
Here the trace at $T$ is bounded by the local $H^1$ norm in $bold(X)'$
on $[T/2,T]$. The convection derivative costs at most
$C M(u) norm(u_t)_1<=C t^(-5/4)$ in $L^2$. The Stokes pressure map
is also bounded from $bold(X)'$ to $Q$ by the energy test and continuous
inf-sup stability. Applying this map to $g'$ proves @eq-press-pt.

*Between nodes.* The discrete pressure primitive is affine on each
cell. Interpolate the errors at its two ends and bound the remaining
interpolation error of the exact primitive. On a regular cell this
error is at most $C k_n^2 t_(n-1)^(-3/2)$ by @eq-press-pt, since the
primitive is exact under linear interpolation for a constant pressure.
This is $O(tau^2)$ even at $alpha=3/4$. On the first two cells use
$2 sqrt(delta) norm(p)_(L^2 (0,t_2;Q))<=C tau^2$ instead.
Apply @eq-press-cumulative to the endpoints and subtract any two
values of the primitive to obtain @eq-press-primitive.
Integration by parts now gives @eq-press-negative.

*An alternative dual argument.* For @eq-press-negative alone,
@eq-press-pt can be avoided. Test by $v in H_0^1 (0,T;Q)$ and put
$v_n=I_n v$, $v_(N+1)=0$. Summation by parts gives
$
  sum_n k_n (overline(p)_n-P^n,v_n)
  =sum_n (cal(P)_(0,n),v_n-v_(n+1)).
$
The sum of the norms of these test differences is at most
$2 integral_0^T norm(v') dif t$ by integrating over adjacent pairs of
intervals and using $v(T)=0$. Apply @eq-press-cumulative.
On $J_n=(t_(n-1),t_n)$ the remaining pairing is that of
$p-I_n p$ and $v-v_n$. Two applications of Poincaré give the bound
$C k_n^2 norm(p')_(L^2 (J_n;Q)) norm(v')_(L^2 (J_n;Q))$ for $n>=3$.
Use $k_n^2<=C tau^2 t$ there. On the startup region the cost is at most
$C delta norm(p)_(L^2 (0,t_2;Q)) norm(v')_(L^2 (0,t_2;Q))$.
Cauchy–Schwarz proves @eq-press-negative.

*Point samples.* For @eq-press-weight use cellwise orthogonality of $p-I_n p$ and
$overline(p)_n-P^n$ after bounding the weight by its cell supremum.
Apply Poincaré once, with
$k_n sigma(t)^(1-alpha)<=C tau t$ on regular intervals and
$sigma(t)^(1-alpha)<=C tau$ at startup, then apply @eq-press-mean.
The same argument applies to the samples because
$sqrt(k_n) norm(p(c_n)-I_n p)<=k_n norm(p')_(L^2 (J_n;Q))$
on regular cells. On the first two cells
$sqrt(delta) norm(p(c_n))<=C$ by $c_n>=delta/2$, and
$sqrt(delta) norm(I_n p)<=norm(p)_(L^2 (J_n;Q))$.
]

The weight has a purpose. On the square let $u=0$,
$p(t)=t^(-1/2)(1+ln(T/t))^(-r)(x-1/2)$ with $r>1/2$ and
$f=nabla p$. This force satisfies @eq-force-class. Both pairs reproduce
every interval mean exactly. Yet on the first interval, writing
$L=1+ln(T/delta)$, the squared pressure norm integrates to a constant
times $L^(1-2r)$, while $delta norm(I_1 p)^2<=C L^(-2r)$.
Even the best constant in time therefore has no positive algebraic
rate in the unweighted $L^2$ norm over this data class.

= Numerical experiments <sec-numerics>

We begin with the unforced problem on $Omega=(0,1)^2$ with $T=1$. We compare
the maximum nodal errors on a fixed spatial mesh, measure spatial differences
at two positive times, and evaluate the energy balance and the first-load criterion.

== Spatial discretization and a nonsmooth initial velocity

The principal study uses the exactly divergence-free Scott–Vogelius
$P_2$–$P_1^"disc"$ pair. We divide the square into $m times m$ cells of width
$ell=1/m$ and split each cell along its southwest–northeast diagonal.
We apply the three-way Alfeld split by joining the barycenter of each original
triangle to its three vertices. For comparison, we use the continuous
Taylor–Hood $P_2$–$P_1$ pair on the original triangulation. Both discretizations
have zero velocity boundary values and a mean-zero pressure. The Alfeld split is the barycentric refinement relevant to
@GuzmanNeilan2018, rather than a six-triangle subdivision.
In both cases $h=max_(K in cal(T)_h) "diam"(K)$.
For these prescribed affine meshes, $h=sqrt(2)/m$; the Alfeld split retains the
longest original edges. Use the skew form throughout and initialize with the
$L^2$ projection $bold(v)_h^0=bb(P)_h bold(v)^0$, $S_h^0=1$.

Take $beta=7/4$ and define
$
  f(x)=[x(1-x)]^beta, quad psi(x, y)=f(x)f(y), quad
  bold(v)^0 (x,y)=mat(f(x)f'(y); -f'(x)f(y)),
$ <eq-numerical-initial>
where $f'(x)=beta[x(1-x)]^(beta-1) (1-2x)$.
This datum belongs to $dot(bold(X)) ∩ L^infinity (Omega)^2$ but not to $H^2 (Omega)^2$.
Indeed, $f$ and $f'$ are bounded, continuous, and zero at both endpoints.
Near zero, $f''(x)$ has a nonzero leading term proportional to $x^(-1/4)$,
which is square-integrable; the endpoint at one is identical. Thus $f in H^2 (0,1)$
and $bold(v)^0 in H_0^1 (Omega)^2$. The two mixed derivatives of $psi$ cancel in
$nabla dot bold(v)^0$. On the other hand, $f'''(x)$ has a nonzero leading term
proportional to $x^(-5/4)$. Hence
$partial_(x x) v_2^0=-f'''(x)f(y)$ is not square-integrable on a strip with
$1/4<y<3/4$, proving the asserted failure of $H^2$ regularity.

We use @eq-explicit-grid with $kappa=5$ ($alpha=4/5$) unless otherwise
specified. The reported $tau$ is the actual largest step. The count $N$
includes both Euler–SAV steps. When stopping at a time $t_*<1$ we scale
the grid to $t_*$ and retain $S_h (t)=exp(-t)$.

For Scott–Vogelius (SV) we can eliminate the pressure exactly. On the
Alfeld split, the rotated gradients of clamped, continuously differentiable
piecewise cubics span the discrete kernel. Indeed any velocity in that
kernel has a streamfunction on the simply connected square. Integrating its
two polynomial first derivatives gives a cubic on each subtriangle.
Continuity of the velocity gives a continuous gradient, and the zero trace
permits the clamped normalization. Conversely every such rotated gradient
belongs to the kernel. If $Z$ maps the Hsieh–Clough–Tocher degrees of
freedom to quadratic velocity coefficients, we use the matrices
$Z^("T") M Z$ and $Z^("T") K Z$ and the load $Z^("T") g$. Here $M,K,g$
denote the velocity mass, stiffness and convection arrays. The two
Stokes solves then use a single Cholesky factorization. A comparison with
the mixed solve on $m=64$, $N=4$, $q=8$ gave a maximum velocity
difference below $3 times 10^(-14)$ at the trial nodes.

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

For each pair, mesh and grading, we require the last two successive
changes in each reference to be at most $5%$ of the smallest nonzero
error in the corresponding study. We apply the criterion separately to
the final and maximum nodal errors. This checks time resolution of the
reference within the chosen finite element space.

For quadratic velocities, degree-six quadrature integrates all polynomial
forms exactly on each triangle. We project the nonpolynomial initial velocity
with a separate degree-12 rule. At $m=32,64$, increasing this degree to
24 changes the projection by at most $1.43 times 10^(-8)$ for Taylor–Hood
(TH) and $1.64 times 10^(-9)$ for SV. At $N=32$ one additional iterative
refinement of the mixed linear solves changes the velocity by less than
$1.2 times 10^(-13)$ on those meshes. For each temporal comparison
both trajectories start from the same computed projection.

We also perturbed the trial and reference together. For TH at $N=256$
and $m=32,64$, with $q=8$ held fixed for this sensitivity check, increasing
the initial quadrature degree from 12 to 24 changed the velocity error
field by at most $6.56 times 10^(-12)$ over the sampled nodes.
Two iterative corrections reduced the final error on $m=64$ from
$1.03 times 10^(-14)$ to $1.22 times 10^(-18)$. The corresponding
maximum nodal errors both round to $7.921 times 10^(-7)$.
For both pairs at $m=16$, $N=8$, $q=32$, changing the quadrature degree
of the discrete forms from 6 to 10 changed the sampled error fields
by less than $9.2 times 10^(-15)$.

== Temporal order and the effect of grading

#let temporal = data("temporal")
#let study = temporal.filter(r => r.kappa == "5")
#result-table(
  ([Pair], [$m$], [$N$], [$tau$], [$q$], [$E_v^T$], [$E_v^"max"$], [$q_v$], [$E_S^"max"$], [$q_S$]),
  study.map(r => (r.pair,r.m,r.N,dec(r.tau,digits:5),r.q,sci(r.Ev_final),
    sci(r.Ev_max),dec(r.order_v,digits:3),sci(r.Es_max),dec(r.order_s,digits:3))),
  [Temporal refinement at $kappa=5$. The two orders use the maximum
    nodal errors. The reference has $q$ substeps per trial interval.],
) <tab-numerical-time>

For $kappa=5$ the last velocity orders on $m=32,64$ are $2.0230$ for TH
and $2.0241$ for SV. The scalar order is $2.0222$ in all four cases.
The final velocity decays rapidly. Its error at $N=256$ is sensitive to
floating-point arithmetic and the details of the linear solve. In contrast,
the maximum error includes the initial layer. We use this latter observable
to compare the temporal rates on the two meshes.

#let fits = data("grading_fits")
#result-table(
  ([Pair], [$kappa$], [$tau$], [$E_v^"max"$], [Fitted $q_v$], [$E_S^"max"$]),
  fits.map(r => (r.pair,r.kappa,dec(r.tau,digits:6),sci(r.Ev_max),
    dec(r.fitted_order_v),sci(r.Es_max))),
  [Grading comparison at $m=32$. The error columns use $N=256$.
    Least-squares slopes use all four levels $N=32,64,128,256$.],
) <tab-numerical-grading>

#figure(image("GradedCNSAV/results/grading.png", width: 100%),
  caption: [Maximum nodal velocity errors at $m=32$ for TH (left) and SV (right).
    The dashed lines have slope two.],
) <fig-numerical-grading>

The uniform grid ($kappa=1$) gives a much smaller fitted slope than the
graded grids. At the critical exponent $kappa=4$, SV gives a fitted order of
$2.0372$ and a last-pair order of $2.0174$.
The results for $kappa=3$ describe a fixed spatial mesh. The proof of a
uniform second-order estimate uses the range in @eq-alpha.

== Spatial differences at positive times

A preliminary TH calculation at $t=1/4$ and $t=1$ showed why late-time
differences are difficult to interpret here. With $m=64$ and a reference
mesh $m=128$, doubling the step count from 32 to 64 changed the reference
at $t=1/4$ by $1.18 times 10^(-7)$ while the measured spatial difference
was only $4.63 times 10^(-10)$. At $t=1$ the corresponding numbers were
$3.37 times 10^(-7)$ and $1.02 times 10^(-8)$. These data do not resolve
spatial convergence.

#result-table(
  ([$t_*$], [$m$], [$m_"ref"$], [$N$], [Mesh difference], [Trial change], [Reference change]),
  data("spatial_screen").filter(r => r.N=="64").map(r =>
    (r.time,r.m,r.m_ref,r.N,sci(r.coarse_fine_difference),sci(r.time_change),sci(r.reference_time_change))),
  [Spatial resolution check for TH. The last two columns compare $N=32$ and $64$
    on the corresponding mesh.],
) <tab-numerical-screen>

We therefore measure TH errors at $t_*=1/40$ and $1/20$ on
$m=2,4,8,16$. The first mesh serves as a coarse comparison. At each observation time we scale
the 32-step graded grid to $t_*$ and divide every interval into $q$
equal substeps. The actual step count is $N=32q$. The first step
therefore scales as $1/q$ relative to the fixed parent grid. This
experiment uses the same nodes on all spatial meshes. For the temporal
order experiments we generate each graded trial grid anew. On the comparison mesh
we increase the polynomial degrees of the velocity and pressure together.
The reference uses velocity degrees $4,5,6$ on $m=16$, with continuous
pressure of degree one less than the velocity. We use degree $3p-1$
quadrature for the discrete forms of velocity degree $p>=3$.
To compare two velocity fields we prolong both to a common refinement
of sufficient polynomial degree and apply its mass matrix. This represents
each field exactly on every subtriangle.

#let spatial = data("space_2_4_8_16")
#result-table(
  ([$t_*$], [$m$], [$h$], [$N$], [$q$], [$m_"ref"$], [$p_"ref"$], [$E_x$], [$q_x$]),
  spatial.map(r => (r.t,r.m,dec(r.h,digits:5),r.N,r.q,r.mref,r.pref,sci(r.Ev),dec(r.order))),
  [Spatial velocity differences in $L^2$ and orders from successive diameter ratios.
    Here $p_"ref"$ is the velocity degree on the reference mesh.],
) <tab-numerical-space>

For each time we check two successive doublings of $N$ on the velocity
difference fields and two successive increases of the reference degree.
We also increase the initial quadrature degree from 24 to 36 and tighten
the linear solves. Each change is compared with $5%$ of the smallest
reported spatial difference at that time.

On the final refinement the measured orders are $3.0039$ and
$3.1533$, respectively. The largest of the two time-refinement changes
was $1.27 times 10^(-7)$ at $t_*=1/40$ and $4.26 times 10^(-8)$ at
$t_*=1/20$ (rounded up). The corresponding thresholds were
$1.53 times 10^(-7)$ and $4.36 times 10^(-8)$. These fixed-time rates
reflect the approximation of a regularized velocity by quadratic
elements. They do not increase the uniform spatial order in @uc-total-error.

== Energy identities and independent space–time refinement

For both finite element families, we test the joint energy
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
Both equations use the same assembled convection. The balance concerns
the joint energy, so the kinetic energy alone may increase.

#result-table(
  ([Pair], [$kappa$], [$N$], [$tau$], [$eta_E$], [$eta_C$], [$G_+$]),
  data("energy").filter(r => r.N=="8").map(r =>
    (r.pair,r.kappa,r.N,dec(r.tau,digits:5),sci(r.eta_E),sci(r.eta_C),sci(r.Gplus))),
  [Energy diagnostics at $m=16$ and $N=8$.],
) <tab-numerical-energy>

Over both pairs, $kappa=1,5$ and $N=4,8,16,32$, the largest relative
one-step defect is $9.33 times 10^(-16)$ and the largest cumulative defect
is $2.00 times 10^(-15)$ to three significant digits. No step increases
the joint energy.

#figure(image("GradedCNSAV/results/energy.png", width: 100%),
  caption: [Joint energy divided by its initial value. Adding the accumulated
    dissipation gives the horizontal curves at one.],
) <fig-numerical-energy>

In the independent-refinement study we fix $kappa=5$ and use all 30
combinations of element pair, $m=16,32,64$ and $N=4,8,16,32,64$.
Each velocity error uses a reference on its own spatial mesh.

#let sweep = data("coupling")
#let history = data("history")
#result-table(
  ([Pair], [$m$], ..(4,8,16,32,64).map(n => [$N=#n$])),
  ("TH","SV").map(pair => (16,32,64).map(m =>
    (pair,str(m),..sweep.filter(r => r.pair==pair and int(r.m)==m).map(r=>sci(r.Ev_max))))).flatten(),
  [Maximum nodal velocity errors for independent temporal and spatial refinement.],
) <tab-numerical-coupling>

On all six spaces the maximum error rises between $N=4$ and $N=8$.
Thereafter it decreases. The fine levels give similar errors across the
meshes, whereas the very coarse levels do not show a monotone order.

== Strong-stability diagnostics

For each finite element family, we use $kappa=5$, $m=16,32,64$, and $N=4m$.
This gives $tau asymp h$ and $delta asymp h^kappa$, hence
$delta(1+abs(ln h))$ is bounded. We evaluate
$
  M_1=max_(0<=n<=N) norm(bold(v)_h^n)_1^2, quad
  M_infinity=max_(1<=n<=N) sigma(t_n)^(1/2)norm(bold(v)_h^n)_(L^infinity)^2,
$
$
  J_t=sum_(n=1)^N tau_n norm(overline(partial)_tau bold(v)_h^n)^2, quad
  J_A=sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
  +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2.
$
For both pairs $M_1$ and $M_infinity$ are bounded independently of
the mesh ratio. The bounds on $J_t$ and $J_A$ use @eq-initial-criterion.
The Stokes norm in $J_A$ uses the
endpoints at startup and the midpoint values thereafter.

We estimate the velocity maximum norm on nested barycentric lattices
in each triangle, including its edges. Starting with four subdivisions
per edge, we double the resolution until two successive relative
changes in the squared maximum are below $10^(-3)$. These are sampled
maxima. For $A_h Q_n$ we solve the mass-matrix Riesz problem with the
discrete divergence constraint and compute its norm using the mass matrix.

#result-table(
  ([Pair], [$m$], [$N$], [$tau$], [$M_1$], [$M_infinity$], [$J_t$], [$J_A$]),
  data("strong_16_32_64").map(r => (r.pair,r.m,r.N,dec(r.tau,digits:5),dec(r.M1,digits:6),
    sci(r.M_inf),dec(r.J_t,digits:7),dec(r.J_A,digits:7))),
  [Strong-stability diagnostics at $N=4m$, $kappa=5$. The sampled maxima
    use two successive relative changes below $10^(-3)$.],
) <tab-numerical-strong>

The two sums are close for this small initial velocity. They are computed
independently from velocity increments and constrained Stokes solves.

== Numerical-history diagnostics

For the same runs, we compute $Lambda_h$ from @hist-history and
$hat(Gamma)_h$ from @hist-full-Gamma. The first quantity is uniformly bounded for
both families by @thm-original.
The second applies to either family and includes the two startup loads.
We use $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for $n>=3$ when computing
the latter quantity. The velocity maximum norm is evaluated as described
above, and $norm(nabla Y_n)_(L^4)$ is evaluated by integrating
$abs(nabla Y_n)^4$ elementwise. For piecewise quadratic velocities this
integrand is polynomial of degree four.

The first load $G_1$ is obtained from the initial convection vector by
a mass solve on the discrete kernel. We evaluate $I_h$ with the same
mass matrix. At fixed $m$ the initial load is independent of $N$.

#result-table(
  ([Pair], [$m$], [$N$], [$Lambda_h$], [$hat(Gamma)_h$], [$I_h$]),
  history.filter(r => int(r.N)==4*int(r.m)).map(r =>
    (r.pair,r.m,r.N,sci(r.Lambda_h),sci(r.Gamma_hat_h),sci(r.delta_G1_sq))),
  [Numerical histories and the weighted first load for the runs in @tab-numerical-strong.],
) <tab-numerical-history>

The full history study includes the 30 independent-refinement runs
and the six runs with $N=4m$, with two common cases. Across these 34
combinations, $Lambda_h<=1.261 times 10^(-4)$,
$hat(Gamma)_h<=6.790 times 10^(-3)$ and $I_h<=5.202 times 10^(-9)$.
These finite measurements test the behavior of the chosen initial velocity.
The uniform estimates follow from the analysis above.

== A solenoidal initial velocity unbounded at one point

The fractional-power datum in @eq-numerical-initial is bounded. To probe
the first-load criterion with a genuinely unbounded velocity, write
$X=x-1/2$, $Y=y-1/2$, $r=sqrt(X^2+Y^2)$ and $R=3/8$. For $0<r<R$ set
$
  s=r^2/R^2, quad L=1+ln(R/r), quad
  psi=Y exp(-s/(1-s)) L^(1/3), quad
  u_0=(partial_y psi,-partial_x psi).
$
Extend $psi$ by zero outside the disk. Near the center,
$(u_0)_1 asymp L^(1/3)$ and $abs(nabla u_0)<=C/(r L^(2/3))$.
Thus the velocity is unbounded but its gradient is square integrable
because $integral_1^infinity L^(-4/3) dif L<infinity$.
Integration by parts outside a disk of radius $epsilon$ produces a
boundary term of order $epsilon (1+ln(R/epsilon))^(1/3)$, which vanishes.
The cutoff and its derivatives vanish at $R$, so $u_0$ is solenoidal
in $H_0^1$. The value assigned at $r=0$ does not affect the weak field.

We hold $N=12$ and $kappa=5$ fixed, so the first step has length
$delta=1/244$. The last column includes the scalar difference quotient
as well as the velocity difference quotient and Stokes term.
#let rough = data("rough_initial")
#result-table(
  ([Pair], [$m$], [$norm(bb(P)_h u_0)_1$], [$norm(bb(P)_h u_0)_(L^infinity)$],
   [$norm(G_1)$], [$I_h$], [$cal(S)_N$]),
  rough.filter(r=>r.initial_degree=="48").map(r =>
    (r.pair,r.m,dec(r.u0_h1),dec(r.u0_linf_sample),dec(r.G1_l2),sci(r.delta_G1_sq),dec(r.strong_sum))),
  [An unbounded initial velocity. We report the sampled maximum of the
    projected field and use degree 48 for the initial load.],
) <tab-rough>

Increasing the initial quadrature degree from 24 to 48 changes $I_h$
by less than $0.054%$ and $cal(S)_N$ by less than $0.009%$. The relative
residual of the first momentum equation is below $1.43 times 10^(-11)$.
The observed first loads are nonmonotone over the meshes tested. Their
finite range does not imply a uniform bound for all $H_0^1$ data.

== Singular external forcing with a spatial jump

With the initial datum @eq-numerical-initial projected using degree 24,
take $m=4$, $kappa=5$ and
$
  f(t,x,y)=t^(-1/4) g(x,y), quad
  g(x,y)=bold(1)_(y<1/2) (1,1)^("T").
$
The jump lies on element edges. Both the normal and tangential components
jump, so $g$ is neither solenoidal nor a gradient. This example is
covered by @thm-forced. We average the singular factor on every interval
$[a,b]$, including reference substeps, using
$4(b^(3/4)-a^(3/4))/(3(b-a))$. We use the same two reference checks
as in the unforced temporal experiment. In @eq-numerical-energy-check
subtract $2tau_n (F_n,Q_n)$ from each residual and its sum from the
cumulative balance.

#let singular = data("singular_TH") + data("singular_SV")
#result-table(
  ([Pair], [$N$], [$q$], [$E_v^"max"$], [Order], [$E_S^"max"$], [Order], [$eta_E$]),
  singular.map(r => (r.pair,r.N,r.q,sci(r.Ev_max),dec(r.order_v),
    sci(r.Es_max),dec(r.order_s),sci(r.eta_E))),
  [Maximum nodal errors for a singular body force. The energy residual
    includes the work of the force.],
) <tab-singular>

The final velocity orders are $2.0235$ for TH and $2.0231$ for SV.
Both scalar orders are $2.0222$. The maximum cumulative balance defect
at the final time is below $6.84 times 10^(-15)$ across all eight runs.

== An exact solution for a dual load

For a separate test of @prop-force-trajectory, let
$p(s)=(1-abs(s-1))_+$ and set
$
  psi(x,y)=integral_0^1 p(3x-r)p(3y-r) dif r, quad
  z=(partial_y psi,-partial_x psi).
$
Differentiating the two linear pieces under the integral shows that
$psi$ is continuously differentiable. Its cubic pieces are separated by
the lines where $3x$, $3y$ or $3(x-y)$ is an integer. Its support lies
in the closed square. Thus $z$ has zero trace and belongs to both
discrete kernels on $m=6$ and their nested refinements. For
$a(t)=t^(5/4)$ prescribe
$
  lr(⟨f(t),v⟩)=a'(t)(z,v)+a(t)(nabla z,nabla v)+a(t)^2 b(z,z,v).
$
The diffusion functional includes the jumps of the normal derivative
of $z$. Retaining the weak form gives the exact continuous and Galerkin
velocity $a(t)z$ with zero pressure and zero initial velocity. In
@eq-force-trajectory the weighted second-derivative term behaves like
$t^(3/2)$ near zero. All three powers in the load are averaged exactly.

On $m=6$ the mass and stiffness integrals give $norm(z)^2=19/15$ and
$norm(z)_1^2=99$. Thus the exact work in the joint energy convention is
$W=2 integral_0^1 lr(⟨f(t),a(t)z⟩) dif t=19/15+396/7$.
We use $W_h=2 sum_n tau_n (F_n,Q_n)$ in the discrete balance.

#result-table(
  ([Pair], [$N$], [$E_v^"max"$], [Order], [$E_S^"max"$], [Order], [$abs(W_h-W)$], [$eta_E$]),
  data("forced_study").map(r => (r.pair,r.N,sci(r.Ev_max),dec(r.order_v),
    sci(r.Es_max),dec(r.order_s),sci(r.work_error),sci(r.eta_E))),
  [Maximum nodal errors against the exact solution, work errors and
    work-corrected step residuals for $kappa=5$.],
) <tab-forced>

The final velocity orders round to $2.0223$ for both pairs. The joint
energy grows from $1$ to about $1.402$ on the finest grid. Subtracting
the work leaves a final balance defect below $3 times 10^(-13)$ on all
ten grids.

We also check @eq-effective-load at every time node. We assemble the
convection in the second form of @eq-trilinear, including the divergence
correction, and solve constrained mass systems for the effective load
and $A_h Q_n$ separately. Both inequalities hold on all $992$ prefixes.
The largest absolute discrepancy in the identity divided by
$1+cal(W)_m$ is below $2.06 times 10^(-14)$.

== Pressure with a singular gradient force

First use the exact velocity of @tab-forced on $m=6$ and add the gradient of
$p=t^(-1/4)(x-2y+1/2)$ to its load. This affine pressure is represented
exactly in both spaces. The velocity and pressure thus have no spatial
approximation error. The only time singularity of the added load is
integrated analytically on every step. We compare with the exact interval
means and the exact primitive using
$
  E_p=norm(overline(p)-P)_k, quad E_I=max_(1<=j<=N) norm(cal(P)_(0,j)).
$
We also evaluate the primitive error in @eq-press-primitive from zero
to each cell midpoint. Its maximum is $E_M$.
The time orders use the ratio of largest steps. In a second experiment
take $u=0$, $p=t^(-1/4)(x^2 y-1/6)$ and $f=nabla p$ with $N=16$.
Both experiments use $T=1$, $kappa=5$. The second comparison fixes the
time grid and uses successive ratios of $h$ for the spatial orders.

#let pressure-data = data("pressure")
#let pressure-table(study,header,caption) = result-table(
  ([Pair], header, [$E_p$], [Order], [$E_I$], [Order], [$E_M$], [Order], [$E_v^"max"$]),
  pressure-data.filter(r=>r.study==study).map(r=>(
    r.pair,if study=="time" { r.N } else { r.m },sci(r.mean_error),dec(r.mean_order),
    sci(r.primitive_error),dec(r.primitive_order),sci(r.mid_error),dec(r.mid_order),sci(r.max_velocity_error))),
  caption)
#pressure-table("time",[$N$],[Temporal pressure errors with an exact nonzero velocity and an affine pressure.]) <tab-pressure-time>

The finest $E_p$ and $E_I$ orders round to $2.0213$ and $2.0215$
for both pairs. The corresponding off-grid order is $1.9837$ for both.
This fixed-space experiment illustrates @eq-press-fixed.
It does not measure a mesh-independent second-order rate for $E_p$.

#pressure-table("space",[$m$],[Spatial pressure errors and maximum velocity response to a pure gradient.]) <tab-pressure-space>

On the finest spatial mesh the orders for $E_p$ and $E_I$ are close
to two. The temporal interpolation error in $E_M$ remains at fixed
$N$, so its last spatial orders drop to $1.4141$ and $0.6786$.
The cubic potential lies outside both pressure spaces. With SV the
discrete velocity remains zero up to roundoff because every velocity
test in the kernel annihilates the gradient. With TH the maximum
velocity decreases from $1.39 times 10^(-4)$ to $9.40 times 10^(-7)$.
Across both studies the largest absolute spatial mean of a recovered
pressure is below $2.27 times 10^(-13)$.

= Conclusions <sec-conclusions>

The two backward Euler steps and the graded Crank–Nicolson steps give a
unique solution and a joint energy identity for every positive step.
For solenoidal $H_0^1$ initial data, the grading in @eq-alpha and sufficiently small
$tau$ independent of $h$, the nodal velocity is uniformly bounded in $H^1$.
Both exactly and weakly divergence-free spaces give the total velocity bound
$C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$.

Averaging the equation reduces consistency to second derivatives.
The localized joint energy estimate controls the sum of midpoint errors
after any positive time $s>=t_2$ by $C tau s^(alpha-1)$ in $H^1$.
In weakly divergence-free spaces we use $s=t_2$ and $s=2tau$ to separate
the two parts of @eq-node-split. Exact divergence freedom instead allows
a short initial interval followed by a small midpoint tail, including
the critical mesh $kappa=4$. Choosing the splitting time
separately for each Stokes spectral band also gives a uniform maximum
norm for the temporal error. The first explicit load characterizes
the boundedness of the full strong sum via @eq-initial-criterion.
Averaging the prescribed force preserves the same joint residuals.
The split of its time derivative in @eq-force-class allows singular
forcing while retaining the temporal and spatial error rates.
Testing the full momentum equation over a time window also gives
@eq-press-cumulative. The shifted time derivative gives the extension
@eq-press-primitive to arbitrary times. The boundary trace in
@eq-press-trace enters the estimate for the individual interval means.
Separating the first velocity increment gives @eq-press-rate independently
of the first convective load.

*Formal verification.* For the homogeneous problem,
`CNSAV.main_on_graded_mixed_mesh` treats general two-sided meshes and
`CNSAV.main_on_explicit_mixed_mesh` specializes the result to @eq-explicit-grid.
Lean counts the Crank–Nicolson steps separately, so its grid index is
$N-2$ for the $N$ steps used here. The scalar damping parameter is $gamma=1/T$.
The proof constructs the Galerkin trajectory and uses the averaged residuals.
For weakly divergence-free velocities it obtains @eq-midpoint-tail by
weighted Cauchy–Schwarz and summation by parts. For exactly divergence-free
velocities it can instead use the diagonal bound in @sec-history-error
and the contractivity of the Crank–Nicolson resolvent.
The formal proof takes the first-order Fortin bound and the mixed Stokes
projection estimate @eq-stokes-approx on reconstructed solutions as inputs.
The spatial comparison assumes the projected error equation, bounds on the
continuous load and its derivative, spatial approximation estimates and
Stokes semigroup estimates, including the bound on the propagated convection
difference. The finite element spaces and their local inequalities are
represented abstractly. At the critical exponent the formal proof uses the
integrated curvature budget and the exact-divergence diagonal estimate.
It constructs the spectral bands of the discrete Stokes operator,
sums their maximum-norm bounds, and proves both inequalities in
@eq-initial-criterion on the computed trajectory.
For prescribed interval loads, `CNSAV.BodyForce`, `CNSAV.ForcedSamples`
and `CNSAV.ForceBounds` prove existence and uniqueness of the discrete
trajectory, the work balance, stability in terms of discrete load norms,
the averaged residual identity, startup consistency, @eq-effective-load,
the first-load lower estimate and the load sum used for high frequencies.
The forced trajectory satisfies the same regular-step error equations
used by the multistep estimates, with the mean load subtracted from
the sampled momentum residual before taking its dual norm. The weighted
regularity argument and the global convergence theorem with forcing
are analytic results of @sec-force outside the formal proof.

For pressure, `CNSAV.ForcedStep.pressure` constructs the unique mixed
multiplier from the kernel equation and the full load.
The two-solve identity @eq-press-unscale is verified directly from
@eq-press-solves for both choices of $lambda$.
`CNSAV.ForcedTrajectory.mass_rates` separates the startup increment
from the later strong identity. The `CNSAV.PressurePair` results
prove the full-test defect decomposition, window estimates, transfer
from kernel tests, fixed-space and uniform mean-pressure rates, the
time-test summations, weighted derivative estimate for $a$ and
interpolation of pressure primitives at arbitrary times. Inputs include the bounded divergence lift,
the spatial and temporal velocity and consistency estimates on the
relevant tests, the Stokes and Neumann estimates in @eq-press-trace
and the Green formula bounds, and the local time Poincaré estimates.
The concrete PDE realizations of these inputs and the logarithmic
example are outside the formalization.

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
$ 1/2 dif/(dif t) norm(bold(v)_h)^2+norm(bold(v)_h)_1^2=0. $ <eq-app-energy>
The strong convection estimate @eq-B-L2 with equal arguments yields
$
  norm(B_h (bold(v)_h,bold(v)_h))<=C norm(bold(v)_h)^(1/2)norm(bold(v)_h)_1 norm(A_h bold(v)_h)^(1/2).
$ <eq-app-convection>
Testing by $A_h bold(v)_h$ and applying Young's inequality gives, for
$g(t)=norm(bold(v)_h (t))_1^2$,
$ g'(t)+norm(A_h bold(v)_h)^2<=C norm(bold(v)_h)^2 g(t)^2. $ <eq-app-H1-diff>
This is an inequality of the form $g'<=f(t)g$ with
$f(t)=C norm(bold(v)_h (t))^2 g(t)$.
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
$ y'+A_h y+B_h (bold(v)_h,y)+B_h (y,bold(v)_h)=0. $ <eq-app-y-equation>
For any $v in dot(bold(X))_h$, the skew form and two-dimensional interpolation give
$
  abs(b(v,bold(v)_h,v))
  <=C norm(bold(v)_h)_1 norm(v)norm(v)_1
  +C norm(bold(v)_h)_(L^4)norm(v)^(1/2)norm(v)_1^(3/2)
  <=1/2 norm(v)_1^2+C norm(v)^2.
$ <eq-app-linear-energy>
The constant is bounded by @eq-app-base.
This estimate retains the divergence correction in the weakly divergence-free
case. Since $b(bold(v)_h,y,y)=0$, testing @eq-app-y-equation by $y$ gives
$ dif/(dif t)norm(y)^2+norm(y)_1^2<=C norm(y)^2. $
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
$ dif/(dif t)norm(y)_1^2+norm(A_h y)^2<=C norm(y)_1^2. $
After multiplication by $t^2$, the weight derivative is
$2t norm(y)_1^2$. Thus @eq-app-y-L2 yields
$ t^2 norm(y(t))_1^2+integral_0^t s^2 norm(A_h y(s))^2 dif s<=C. $ <eq-app-y-H1>
Finally, @eq-app-y-equation and @eq-app-linear-strong imply
$ norm(eta)^2<=C(norm(A_h y)^2+norm(y)_1^2). $
Consequently
$ integral_0^T s^2 norm(eta(s))^2 dif s<=C. $ <eq-app-eta-integral>
This estimate supplies the derivative-of-weight term in the next step.

== The second time derivative in the $L^2$ norm

Differentiate @eq-app-y-equation:
$ eta'+A_h eta+B_h (bold(v)_h,eta)+B_h (eta,bold(v)_h)=-2B_h (y,y). $ <eq-app-eta-equation>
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
$1/4$ in place of $1/2$, and allocate another $1/4$ to the forcing term.
This yields
$
  dif/(dif t)norm(eta)^2+norm(eta)_1^2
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
$ norm(A_h y)<=norm(eta)+C norm(y)_1^(1/2)norm(A_h y)^(1/2). $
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
  dif/(dif t)norm(eta)_1^2+norm(A_h eta)^2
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
$ norm(A_h bold(v)_h)<=norm(y)+C norm(A_h bold(v)_h)^(1/2). $
Absorption and @eq-app-y-L2 yield
$ norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))<=C_T t^(-1/2). $
Together with @eq-app-base, @eq-app-y-H1, and @eq-app-eta-H1, these are the
claims of @lem-smoothing. Replacing $t$ by $sigma(t)=min(1, t)$ only changes
constants on the fixed interval $[0,T]$.
All constants depend on uniform spatial inequalities and the initial $H^1$
norm, not on the possibly large fixed-$h$ values of $partial_t bold(v)_h (0)$ or $partial_(t t) bold(v)_h (0)$.
#h(1fr) $square$

#pagebreak(weak: true)
#heading(numbering: none)[Contributions]

The author proposed the extrapolated CN–SAV method for smooth initial
velocities. GPT (6.2 Astra and 6.3 Astra) contributed to the extension to
solenoidal $H_0^1$ initial data and the development of the graded-mesh
error analysis. Its work included the weighted Galerkin estimates,
time-averaged consistency and the joint velocity–scalar error identity.
It developed the argument that recovers nodal errors from localized
midpoint dissipation. Splitting the resulting alternating sum at the
initial layer allowed the second-order temporal estimate to extend from
exactly to weakly divergence-free spaces without a mesh restriction.

GPT also developed the spatial comparison retaining the pressure in the
Stokes load, the extension to singular body forces and the pressure
estimates based on time integration and a boundary trace argument. It helped write
and revise the manuscript, implemented the Taylor–Hood and Scott–Vogelius
experiments in Julia, and formalized the Galerkin evolution, stability
and error arguments in Lean within the scope stated in @sec-conclusions.

#bibliography(bytes(bib-data.text), style: "springer-mathphys")

