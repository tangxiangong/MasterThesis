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
  *Proof.* #body #h(0.5em)#h(1fr) $square$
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
HeywoodRannacher1982:
  type: Article
  title: "Finite element approximation of the nonstationary Navier–Stokes problem. I. Regularity of solutions and second-order error estimates for spatial discretization"
  author: ["Heywood, John G.", "Rannacher, Rolf"]
  date: 1982
  page-range: 275-311
  serial-number:
    doi: "10.1137/0719018"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 19
    issue: 2
HeywoodRannacher1988:
  type: Article
  title: "Finite element approximation of the nonstationary Navier–Stokes problem. III. Smoothing property and higher order error estimates for spatial discretization"
  author: ["Heywood, John G.", "Rannacher, Rolf"]
  date: 1988
  page-range: 489-512
  serial-number:
    doi: "10.1137/0725032"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 25
    issue: 3
HeywoodRannacher1990:
  type: Article
  title: "Finite-element approximation of the nonstationary Navier–Stokes problem. Part IV: error analysis for second-order time discretization"
  author: ["Heywood, John G.", "Rannacher, Rolf"]
  date: 1990
  page-range: 353-384
  serial-number:
    doi: "10.1137/0727022"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 27
    issue: 2
KelloggOsborn1976:
  type: Article
  title: "A regularity result for the Stokes problem in a convex polygon"
  author: ["Kellogg, R. B.", "Osborn, J. E."]
  date: 1976
  page-range: 397-431
  serial-number:
    doi: "10.1016/0022-1236(76)90035-5"
  parent:
    title: "Journal of Functional Analysis"
    volume: 21
    issue: 4
GrisvardConvex:
  type: Chapter
  title: "Second-order elliptic boundary value problems in convex domains"
  author: "Grisvard, Pierre"
  date: 2011
  page-range: 132-181
  serial-number:
    doi: "10.1137/1.9781611972030.ch3"
  parent:
    type: Book
    title: "Elliptic Problems in Nonsmooth Domains"
    publisher: "SIAM"
GiraultRaviart1986:
  type: Book
  title: "Finite Element Methods for Navier–Stokes Equations: Theory and Algorithms"
  author: ["Girault, Vivette", "Raviart, Pierre-Arnaud"]
  date: 1986
  publisher: "Springer"
  serial-number:
    doi: "10.1007/978-3-642-61623-5"
BoffiBrezziFortin2013:
  type: Book
  title: "Mixed Finite Element Methods and Applications"
  author: ["Boffi, Daniele", "Brezzi, Franco", "Fortin, Michel"]
  date: 2013
  publisher: "Springer"
  serial-number:
    doi: "10.1007/978-3-642-36519-5"
John2016:
  type: Book
  title: "Finite Element Methods for Incompressible Flow Problems"
  author: "John, Volker"
  date: 2016
  publisher: "Springer"
  serial-number:
    doi: "10.1007/978-3-319-45750-5"
Ciarlet2002:
  type: Book
  title: "The Finite Element Method for Elliptic Problems"
  author: "Ciarlet, Philippe G."
  date: 2002
  publisher: "SIAM"
  serial-number:
    doi: "10.1137/1.9780898719208"
ScottZhang1990:
  type: Article
  title: "Finite element interpolation of nonsmooth functions satisfying boundary conditions"
  author: ["Scott, L. Ridgway", "Zhang, Shangyou"]
  date: 1990
  page-range: 483-493
  serial-number:
    doi: "10.1090/S0025-5718-1990-1011446-7"
  parent:
    title: "Mathematics of Computation"
    volume: 54
    issue: 190
Rannacher1984:
  type: Article
  title: "Finite element solution of diffusion problems with irregular data"
  author: "Rannacher, Rolf"
  date: 1984
  page-range: 309-327
  serial-number:
    doi: "10.1007/BF01390130"
  parent:
    title: "Numerische Mathematik"
    volume: 43
    issue: 2
Thomee2006:
  type: Book
  title: "Galerkin Finite Element Methods for Parabolic Problems"
  author: "Thomée, Vidar"
  edition: 2
  date: 2006
  publisher: "Springer"
  serial-number:
    doi: "10.1007/3-540-33122-0"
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
HeSun2007:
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
He2008:
  type: Article
  title: "The Euler implicit/explicit scheme for the 2D time-dependent Navier–Stokes equations with smooth or non-smooth initial data"
  author: "He, Yinnian"
  date: 2008
  page-range: 2097-2124
  serial-number:
    doi: "10.1090/S0025-5718-08-02127-3"
  parent:
    title: "Mathematics of Computation"
    volume: 77
    issue: 264
He2012:
  type: Article
  title: "The Crank–Nicolson/Adams–Bashforth scheme for the time-dependent Navier–Stokes equations with nonsmooth initial data"
  author: "He, Yinnian"
  date: 2012
  page-range: 155-187
  serial-number:
    doi: "10.1002/num.20613"
  parent:
    title: "Numerical Methods for Partial Differential Equations"
    volume: 28
    issue: 1
Ingram2013:
  type: Article
  title: "A new linearly extrapolated Crank–Nicolson time-stepping scheme for the Navier–Stokes equations"
  author: "Ingram, Ross"
  date: 2013
  page-range: 1953-1973
  serial-number:
    doi: "10.1090/S0025-5718-2013-02678-6"
  parent:
    title: "Mathematics of Computation"
    volume: 82
    issue: 284
GuoHe2018:
  type: Article
  title: "Unconditional convergence and optimal L² error estimates of the Crank–Nicolson extrapolation FEM for the nonstationary Navier–Stokes equations"
  author: ["Guo, Yingwen", "He, Yinnian"]
  date: 2018
  page-range: 134-152
  serial-number:
    doi: "10.1016/j.camwa.2017.08.034"
  parent:
    title: "Computers & Mathematics with Applications"
    volume: 75
    issue: 1
LMW2021:
  type: Article
  title: "Second-order convergence of the linearly extrapolated Crank–Nicolson method for the Navier–Stokes equations with H¹ initial data"
  author: ["Li, Buyang", "Ma, Shu", "Wang, Na"]
  date: 2021
  page-range: "Article 70"
  serial-number:
    doi: "10.1007/s10915-021-01588-8"
  parent:
    title: "Journal of Scientific Computing"
    volume: 88
    issue: 3
LMU2022:
  type: Article
  title: "Analysis of fully discrete finite element methods for 2D Navier–Stokes equations with critical initial data"
  author: ["Li, Buyang", "Ma, Shu", "Ueda, Yuki"]
  date: 2022
  page-range: 2105-2139
  serial-number:
    doi: "10.1051/m2an/2022073"
  parent:
    title: "ESAIM: Mathematical Modelling and Numerical Analysis"
    volume: 56
    issue: 6
ChuWangWangZhang2023:
  type: Article
  title: "Optimal-order convergence of a two-step BDF method for the Navier–Stokes equations with H¹ initial data"
  author: ["Chu, Tianyang", "Wang, Jilu", "Wang, Na", "Zhang, Zhimin"]
  date: 2023
  page-range: "Article 62"
  serial-number:
    doi: "10.1007/s10915-023-02270-x"
  parent:
    title: "Journal of Scientific Computing"
    volume: 96
    issue: 2
BirGoswamiPani2024:
  type: Article
  title: "Optimal error estimates of the penalty finite element method for the unsteady Navier–Stokes equations with nonsmooth initial data"
  author: ["Bir, Bikram", "Goswami, Deepjyoti", "Pani, Amiya K."]
  date: 2024
  page-range: "Article 51"
  serial-number:
    doi: "10.1007/s10915-023-02445-6"
  parent:
    title: "Journal of Scientific Computing"
    volume: 98
    issue: 2
YuChen2025:
  type: Article
  title: "Third-order convergence of three-step BDF method for Navier–Stokes equations with H¹ initial data"
  author: ["Yu, Fan", "Chen, Minghua"]
  date: 2025
  page-range: "Article 26"
  serial-number:
    doi: "10.1007/s10915-025-02837-w"
  parent:
    title: "Journal of Scientific Computing"
    volume: 103
    issue: 1
YangWangJin2025:
  type: Article
  title: "Robust error estimates for second-order stabilization finite element method for Navier–Stokes equations with small viscosity and nonsmooth initial data"
  author: ["Yang, Shuo", "Wang, Wansheng", "Jin, Chengyu"]
  date: 2025
  page-range: e23166
  serial-number:
    doi: "10.1002/num.23166"
  parent:
    title: "Numerical Methods for Partial Differential Equations"
    volume: 41
    issue: 1
LiRaoZhangZhou2025:
  type: Article
  title: "Numerical analysis of 2D Navier–Stokes equations with nonsmooth initial value in the critical space"
  author: ["Li, Buyang", "Rao, Qiqi", "Zhang, Hui", "Zhou, Zhi"]
  date: 2025
  serial-number:
    doi: "10.48550/arXiv.2510.00393"
  parent:
    title: "arXiv preprint arXiv:2510.00393"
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
SXY2019:
  type: Article
  title: "A new class of efficient and robust energy stable schemes for gradient flows"
  author: ["Shen, Jie", "Xu, Jie", "Yang, Jiang"]
  date: 2019
  page-range: 474-506
  serial-number:
    doi: "10.1137/17M1150153"
  parent:
    title: "SIAM Review"
    volume: 61
    issue: 3
LYD2019:
  type: Article
  title: "Numerical approximation of incompressible Navier–Stokes equations based on an auxiliary energy variable"
  author: ["Lin, Lianlei", "Yang, Zhiguo", "Dong, Suchuan"]
  date: 2019
  page-range: 1-22
  serial-number:
    doi: "10.1016/j.jcp.2019.03.012"
  parent:
    title: "Journal of Computational Physics"
    volume: 388
HSY2020:
  type: Article
  title: "A highly efficient and accurate new scalar auxiliary variable approach for gradient flows"
  author: ["Huang, Fukeng", "Shen, Jie", "Yang, Zhiguo"]
  date: 2020
  page-range: A2514-A2536
  serial-number:
    doi: "10.1137/19M1298627"
  parent:
    title: "SIAM Journal on Scientific Computing"
    volume: 42
    issue: 4
LS2020:
  type: Article
  title: "Error analysis of the SAV-MAC scheme for the Navier–Stokes equations"
  author: ["Li, Xiaoli", "Shen, Jie"]
  date: 2020
  page-range: 2465-2491
  serial-number:
    doi: "10.1137/19M1288267"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 58
    issue: 5
HuangShen2021:
  type: Article
  title: "Stability and error analysis of a class of high-order IMEX schemes for Navier–Stokes equations with periodic boundary conditions"
  author: ["Huang, Fukeng", "Shen, Jie"]
  date: 2021
  page-range: 2926-2954
  serial-number:
    doi: "10.1137/21M1404144"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 59
    issue: 6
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
ZhangYuan2022:
  type: Article
  title: "Unconditional stability and optimal error estimates of Euler implicit/explicit-SAV scheme for the Navier–Stokes equations"
  author: ["Zhang, Tong", "Yuan, JinYun"]
  date: 2022
  page-range: "Article 1"
  serial-number:
    doi: "10.1007/s10915-021-01681-y"
  parent:
    title: "Journal of Scientific Computing"
    volume: 90
    issue: 1
HHZ2023:
  type: Article
  title: "Analysis of divergence-free H¹ conforming FEM with IMEX-SAV scheme for the Navier–Stokes equations at high Reynolds number"
  author: ["Han, Yongbin", "Hou, Yanren", "Zhang, Min"]
  date: 2023
  page-range: 557-582
  serial-number:
    doi: "10.1090/mcom/3790"
  parent:
    title: "Mathematics of Computation"
    volume: 92
    issue: 340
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
LiShen2023:
  type: Article
  title: "Error estimate of a consistent splitting GSAV scheme for the Navier–Stokes equations"
  author: ["Li, Xiaoli", "Shen, Jie"]
  date: 2023
  page-range: 62-74
  serial-number:
    doi: "10.1016/j.apnum.2023.03.004"
  parent:
    title: "Applied Numerical Mathematics"
    volume: 188
HuangShen2023:
  type: Article
  title: "Stability and error analysis of a second-order consistent splitting scheme for the Navier–Stokes equations"
  author: ["Huang, Fukeng", "Shen, Jie"]
  date: 2023
  page-range: 2408-2433
  serial-number:
    doi: "10.1137/23M1556022"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 61
    issue: 5
JiLiao2024:
  type: Article
  title: "A unified L² norm error analysis of SAV-BDF schemes for the incompressible Navier–Stokes equations"
  author: ["Ji, Bingquan", "Liao, Hong-Lin"]
  date: 2024
  page-range: "Article 5"
  serial-number:
    doi: "10.1007/s10915-024-02555-9"
  parent:
    title: "Journal of Scientific Computing"
    volume: 100
    issue: 1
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
Qi2025:
  type: Article
  title: "Numerical analysis of a linear second-order energy-stable auxiliary variable method for the incompressible Navier–Stokes equations"
  author: "Qi, Longzhao"
  date: 2025
  page-range: "Article 108561"
  serial-number:
    doi: "10.1016/j.cnsns.2024.108561"
  parent:
    title: "Communications in Nonlinear Science and Numerical Simulation"
    volume: 142
ZhangHuangHe2025:
  type: Article
  title: "On unconditional stability of a variable time step scheme for the incompressible Navier–Stokes equations"
  author: ["Zhang, Yalan", "Huang, Pengzhan", "He, Yinnian"]
  date: 2025
  page-range: 1524-1547
  serial-number:
    doi: "10.4208/jcm.2407-m2023-0108"
  parent:
    title: "Journal of Computational Mathematics"
    volume: 43
    issue: 6
ZhangHuang2025:
  type: Article
  title: "Variable time filter approach for the incompressible Navier–Stokes equations based on a scalar auxiliary variable"
  author: ["Zhang, Yalan", "Huang, Pengzhan"]
  date: 2025
  page-range: 121-145
  serial-number:
    doi: "10.30546/1683-6154.24.1.2025.121"
  parent:
    title: "Applied and Computational Mathematics"
    volume: 24
    issue: 1
LinShiue2025:
  type: Article
  title: "On the unconditional long-time L² stability of the SAV-BDF2 time-stepping schemes for the forced Navier–Stokes equations with nonsmooth initial data"
  author: ["Lin, Quen-Yi", "Shiue, Ming-Cheng"]
  date: 2025
  page-range: "Article 109665"
  serial-number:
    doi: "10.1016/j.aml.2025.109665"
  parent:
    title: "Applied Mathematics Letters"
    volume: 171
LanLiuJu2026:
  type: Article
  title: "Robust error analysis of stabilized linear EMAC-ESAV finite element schemes for the incompressible Navier–Stokes equations"
  author: ["Lan, Rihui", "Liu, Mengyao", "Ju, Lili"]
  date: 2026
  page-range: 1143-1185
  serial-number:
    doi: "10.1090/mcom/4087"
  parent:
    title: "Mathematics of Computation"
    volume: 95
    issue: 359
HuangShen2026:
  type: Article
  title: "Stability and error analysis of a new class of higher-order consistent splitting schemes for the Navier–Stokes equations"
  author: ["Huang, Fukeng", "Shen, Jie"]
  date: 2026
  page-range: 2789-2816
  serial-number:
    doi: "10.1090/mcom/4132"
  parent:
    title: "Mathematics of Computation"
    volume: 95
    issue: 362
HuangShenWang2026:
  type: Article
  title: "High-order long-time stable methods for the forced incompressible Navier–Stokes equations"
  author: ["Huang, Fukeng", "Shen, Jie", "Wang, Xiaoming"]
  date: 2026
  serial-number:
    doi: "10.48550/arXiv.2611.10436"
  parent:
    title: "arXiv preprint arXiv:2611.10436"
TaylorHood1973:
  type: Article
  title: "A numerical solution of the Navier–Stokes equations using the finite element technique"
  author: ["Taylor, Cedric", "Hood, P."]
  date: 1973
  page-range: 73-100
  serial-number:
    doi: "10.1016/0045-7930(73)90027-3"
  parent:
    title: "Computers & Fluids"
    volume: 1
    issue: 1
Chen2014:
  type: Article
  title: "A simple construction of a Fortin operator for the two dimensional Taylor–Hood element"
  author: "Chen, Long"
  date: 2014
  page-range: 1368-1373
  serial-number:
    doi: "10.1016/j.camwa.2014.09.003"
  parent:
    title: "Computers & Mathematics with Applications"
    volume: 68
    issue: 10
DieningStornTscherpel2022:
  type: Article
  title: "Fortin operator for the Taylor–Hood element"
  author: ["Diening, Lars", "Storn, Johannes", "Tscherpel, Tabea"]
  date: 2022
  page-range: 671-689
  serial-number:
    doi: "10.1007/s00211-021-01260-1"
  parent:
    title: "Numerische Mathematik"
    volume: 150
    issue: 2
ScottVogelius1985:
  type: Article
  title: "Norm estimates for a maximal right inverse of the divergence operator in spaces of piecewise polynomials"
  author: ["Scott, L. Ridgway", "Vogelius, Michael"]
  date: 1985
  page-range: 111-143
  serial-number:
    doi: "10.1051/m2an/1985190101111"
  parent:
    title: "RAIRO Modélisation Mathématique et Analyse Numérique"
    volume: 19
    issue: 1
ArnoldQin1992:
  type: Chapter
  title: "Quadratic velocity/linear pressure Stokes elements"
  author: ["Arnold, Douglas N.", "Qin, Jinshui"]
  date: 1992
  page-range: 28-34
  parent:
    type: Book
    title: "Advances in Computer Methods for Partial Differential Equations–VII"
    editor: ["Vichnevetsky, R.", "Knight, D.", "Richter, G."]
    publisher: "IMACS"
JLMNR2017:
  type: Article
  title: "On the divergence constraint in mixed finite element methods for incompressible flows"
  author: ["John, Volker", "Linke, Alexander", "Merdon, Christian", "Neilan, Michael", "Rebholz, Leo G."]
  date: 2017
  page-range: 492-544
  serial-number:
    doi: "10.1137/15M1047696"
  parent:
    title: "SIAM Review"
    volume: 59
    issue: 3
GuzmanNeilan2018:
  type: Article
  title: "Inf-sup stable finite elements on barycentric refinements producing divergence-free approximations in arbitrary dimensions"
  author: ["Guzmán, Johnny", "Neilan, Michael"]
  date: 2018
  page-range: 2826-2844
  serial-number:
    doi: "10.1137/17M1153467"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 56
    issue: 5
GuzmanScott2019:
  type: Article
  title: "The Scott–Vogelius finite elements revisited"
  author: ["Guzmán, Johnny", "Scott, L. Ridgway"]
  date: 2019
  page-range: 515-529
  serial-number:
    doi: "10.1090/mcom/3346"
  parent:
    title: "Mathematics of Computation"
    volume: 88
    issue: 316
SonnerRichter2020:
  type: Article
  title: "Second order pressure estimates for the Crank–Nicolson discretization of the incompressible Navier–Stokes equations"
  author: ["Sonner, Florian", "Richter, Thomas"]
  date: 2020
  page-range: 375-409
  serial-number:
    doi: "10.1137/18M1234813"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 58
    issue: 1
GarciaArchillaJohnNovo2026:
  type: Article
  title: "Error analysis of BDF schemes for the evolutionary incompressible Navier–Stokes equations"
  author: ["García-Archilla, Bosco", "John, Volker", "Novo, Julia"]
  date: 2026
  page-range: 2305-2340
  serial-number:
    doi: "10.1137/25M1770606"
  parent:
    title: "SIAM Journal on Numerical Analysis"
    volume: 64
    issue: 6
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
  We analyze a Crank–Nicolson mixed finite element method for the
  two-dimensional incompressible Navier–Stokes equations with solenoidal initial
  velocity in $H_0^1 (Omega)^2$. Both velocity factors in the convective term are
  extrapolated explicitly, and a prescribed exponential scalar auxiliary
  variable (SAV) yields a joint modified-energy identity. Two backward
  Euler–SAV startup steps precede the Crank–Nicolson–SAV steps on a time mesh
  graded near $t=0$ with exponent $3/4<alpha<1$; the critical endpoint
  $alpha=3/4$ is also admitted for pointwise divergence-free elements. We prove
  unique solvability and unconditional joint energy stability for arbitrary
  positive step sizes. For sufficiently small maximum step size $tau$
  independent of the spatial mesh size $h$, both weakly and pointwise
  divergence-free conforming mixed pairs yield uniform nodal $H^1$ stability and
  the total $L^2$ velocity error bound
  $C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$, where
  $sigma(t)=min(1,t)$, without any coupling between $tau$ and $h$. A dyadic
  spectral decomposition of the discrete Stokes operator gives a
  mesh-independent $L^infinity$ bound on the temporal error and shows that the
  combined discrete Stokes and time-difference strong sum is uniformly bounded
  if and only if the weighted initial convective load
  $delta norm(B_h (bb(P)_h bold(v)^0,bb(P)_h bold(v)^0))^2$ remains bounded.
  The strong sum has sharp order $1+delta (ln(1/h))^(1/3)$ for one fixed
  unbounded initial velocity and $1+delta ln(1/h)$ in the worst case
  over the solenoidal $H_0^1$ unit ball.
  With exact interval-averaged forcing on $(t_(n-1),t_n]$, energy stability
  accommodates finite $L^2$-valued measures and impulses, while the convergence
  bounds extend to singular body forces such as $t^(-q) g$ ($g in L^2 (Omega)^2$,
  $0<q<1/2$); a counterexample shows that square-integrability alone does not
  suffice. For the recovered mixed pressure under the full-load convergence
  hypotheses and first-order pressure approximation, the time-integrated
  primitive error is $O(h+tau^2)$ uniformly over arbitrary time intervals, and a
  Stokes boundary-trace transfer gives the step-weighted discrete $L^2$-in-time
  interval-mean bound $O(sqrt(h)+tau)$ under the stated Neumann regularity and
  spatial approximation assumptions, independently of the initial convective
  load. Numerical experiments with Taylor–Hood and Scott–Vogelius elements
  illustrate the theoretical estimates.
]
#v(0.3em)
*Keywords:* Navier–Stokes equations; scalar auxiliary variable; Crank–Nicolson;
nonsmooth initial data; graded time mesh; finite element error analysis.

= Introduction <sec-intro>

Linearly implicit time discretizations of the two-dimensional incompressible
Navier–Stokes equations keep the viscous term implicit while avoiding nonlinear
iterations at each step. When the initial velocity $bold(v)^0$ belongs only to
the solenoidal subspace of $H_0^1 (Omega)^2$, establishing second-order temporal
accuracy becomes delicate. Even smooth initial velocities on bounded domains
generally fail to satisfy the nonlocal compatibility conditions at $t=0$, and
for $H^1$ initial data higher spatial and temporal derivatives may be singular
near $t=0$ @HeywoodRannacher1982 @HeywoodRannacher1988 @HeywoodRannacher1990
(see also @John2016). In particular, the weighted smoothing bounds for the
spatially semidiscrete Galerkin velocity $bold(v)_h (t)$ take the form
$norm(partial_t^m bold(v)_h (t))_(H^1)<=C t^(-m)$ for $m=1,2$ on $(0,T]$
(Lemma 2.2 of @LMW2021 and @lem-smoothing below), with analogous estimates for
the continuous solution @HeywoodRannacher1982. Because the Crank–Nicolson scheme
lacks strong high-frequency damping, irregular initial data can cause order
reduction and persistent temporal oscillations unless the initial layer is
damped. For linear parabolic problems with irregular initial data, Rannacher
@Rannacher1984 showed how replacing the first Crank–Nicolson step with two
backward Euler half-steps restores second-order accuracy at times bounded
away from zero. See also @Thomee2006.

For spatial discretization with $H^1$ initial data on convex polygons,
combining the smoothing analysis of Heywood and Rannacher @HeywoodRannacher1982
@HeywoodRannacher1988 with the polygonal Dirichlet Stokes regularity of Kellogg
and Osborn @KelloggOsborn1976 yields time-weighted second-order $L^2$ spatial
error bounds; in particular, Hill and Süli (Theorem 4.5 of @HillSuli2000) proved
an $O(h^2 sigma(t)^(-1/2))$ bound in $L^2$ together with an $O(h sigma(t)^(-1/2))$
gradient estimate under their approximation hypotheses.

For smooth data, He and Sun @HeSun2007, Ingram @Ingram2013, and Guo and He
@GuoHe2018 analyzed Crank–Nicolson finite element methods using Adams–Bashforth
or linear extrapolation for convection. With nonsmooth data, the stability
conditions and error bounds depend on the regularity of the initial velocity.
For the two-dimensional implicit–explicit Euler method, He @He2008 proved
stability under $tau abs(ln h)<=C_0$ for $H^1$ data and $tau h^(-2)<=C_0$ for
$L^2$ data. The time-weighted estimate for $H^1$ data gives first-order
accuracy at fixed positive times. For the uniform-step Crank–Nicolson/Adams–Bashforth
scheme, He @He2012 obtained an $O(tau^(3/2))$ temporal error bound for the
velocity in $L^2$ with $H^1$ initial data. The stability condition is
$tau abs(ln h)<=C_0$ for $H^1$ data and relaxes to $tau<=C_0$ for
$H^1 inter L^infinity$ data. Bir, Goswami, and Pani @BirGoswamiPani2024 derived
time-weighted error estimates for a penalty finite element method with
backward Euler time stepping.

Refining the time mesh near $t=0$ can restore second-order accuracy. For
solenoidal $H^1$ initial data without extra compatibility conditions, Li, Ma,
and Wang @LMW2021 proved second-order temporal convergence without $tau$–$h$
coupling for a linearly extrapolated Crank–Nicolson finite element method
initialized by two semi-implicit Euler steps, and Chu, Wang, Wang, and Zhang
@ChuWangWangZhang2023 established mesh-uncoupled second-order convergence for a
linearly extrapolated two-step BDF finite element method on locally refined
variable time grids. For $H^1$ initial data, Yu and Chen @YuChen2025 obtained
third-order temporal convergence for a semi-implicit three-step BDF method
on modified graded meshes. Yang, Wang, and Jin @YangWangJin2025 treated small
viscosities using variable-step BDF2 with grad-div stabilization and local
time refinement adapted to the viscosity. Our estimates are for unit
viscosity and make no claim of uniformity in the vanishing-viscosity limit.

For initial data in the critical space $L^2$, Li, Ma, and Ueda @LMU2022
proved first-order convergence in time and space at fixed positive times
on graded meshes without a CFL restriction. Li, Rao, Zhang, and Zhou
@LiRaoZhangZhou2025 combine graded IMEX Runge–Kutta stepping with mixed
finite elements and a divergence-free Raviart–Thomas projection. Their
time-weighted velocity estimates give second order in time and nearly
second order in space. In particular, their short-time semidiscrete
$L^2$ error bound is $C t^(-1+epsilon) h^(2-2epsilon)$ for arbitrarily
small $epsilon>0$.

The Crank–Nicolson method of Li, Ma, and Wang @LMW2021 extrapolates the
advecting velocity and evaluates the transported velocity at the current
midpoint. Skew-symmetry then cancels convection in the momentum energy
balance. Each step requires solving a velocity-dependent, generally
nonsymmetric linear system. Extrapolating both factors moves convection
out of the velocity block, but the convective term then need not vanish
when tested against the midpoint velocity.

Scalar auxiliary variable (SAV) methods offer an alternative mechanism for
treating the entire convective nonlinearity explicitly while maintaining a
discrete energy identity and velocity-independent Stokes operators. Introduced
by Shen, Xu, and Yang @SXY2018 and developed systematically in @SXY2019 for
gradient flows (with a generalized formulation based on a shifted total free
energy in @HSY2020), auxiliary-variable techniques were adapted to
incompressible Navier–Stokes flow by Lin, Yang, and Dong @LYD2019. Li and Shen
@LS2020 established rigorous error estimates and second-order convergence for a
SAV–MAC scheme on smooth flows under a time-step restriction, and Li, Shen, and
Liu @LLS2022 introduced the prescribed exponential auxiliary variable
$q(t)=exp(-t/T)$ for Navier–Stokes pressure-correction methods, proving
unconditional energy stability for first- and second-order schemes in the
absence of external forcing together with rigorous two-dimensional first-order
velocity and pressure error estimates for smooth solutions.

For smooth solutions, fixed-step error analyses cover high-order IMEX–SAV
schemes on periodic domains @HuangShen2021 and SAV–BDF schemes in the $L^2$
norm @JiLiao2024. Finite element studies include the first-order
implicit–explicit Euler scheme of Zhang and Yuan @ZhangYuan2022,
divergence-free $H^1$-conforming elements @HHZ2023, and stabilized
EMAC–ESAV schemes @LanLiuJu2026. Qi @Qi2025 combined BDF2 with explicit
convection and constant-coefficient Stokes solves. In that formulation the
auxiliary variable satisfies $Q'(t)=b(u,u,u)=0$ and $Q(0)=1$, so
$Q(t)=1$ at the continuous level. The present scheme uses the exponential
variable of @LLS2022 and grades the time steps near zero.

For no-slip boundary conditions, time-semidiscrete analyses of consistent
splitting with a generalized SAV (GSAV) include the first-order method of
Li and Shen @LiShen2023 and the second-order method of Huang and Shen
@HuangShen2023. By shifting the Taylor expansion point, Huang and Shen
@HuangShen2026 obtained higher-order time discretizations without an
auxiliary variable.

Di, Ma, Shen, and Zhang @DMSZ2023 analyzed a variable-step IMEX–BDF2 SAV
Fourier spectral method on periodic domains under an upper bound on adjacent
step ratios. Zhang, Huang, and He @ZhangHuangHe2025 proved unconditional
stability of a variable-step backward Euler mixed finite element scheme
with an exponential SAV.
Zhang and Huang @ZhangHuang2025 apply a variable time filter to the
backward Euler velocity and pressure updates and advance the exponential
SAV by variable-step BDF2. Their analysis assumes bounded step ratios,
initial velocity in the domain of the Stokes operator and
$u_(t t t) in L^2 (0,T;L^2 (Omega)^2)$. In their Theorem 5, the assumed
first-step errors in the $H^1$ norm of the velocity and in the scalar
are bounded by a spatial approximation term plus a constant times the
square of the mean step size. Our estimates use the maximum step size $tau$.

For nonsmooth initial data, Chang and Shiue @ChangShiue2024 obtained
unconditional $H^2$ stability for implicit–explicit Euler SAV methods
with regularization at startup. For forced flows, Lin and Shiue
@LinShiue2025 established unconditional long-time $L^2$ stability of
SAV–BDF2 after regularizing the initial velocity to $H^1$ while retaining
control of its $L^2$ norm.
In a preprint on forced flows, Huang, Shen, and Wang @HuangShenWang2026
study corrections to order-$k$ linear predictors ($k>=1$) with provisional
velocities in $H^2$.
Their time-discrete bounds on arbitrary positive time grids assume
$sup_(t>=0) norm(f(t))_(L^2)<infinity$ and appropriate correction parameters.
One SAV gives a uniform-in-time $L^2$ bound in two and three dimensions.
With two SAVs they also obtain a uniform-in-time $H^1$ bound in two dimensions
on $C^3$ domains for initial velocities in $H^(1+s)$ ($0<s<=1$)
and suitably initialized histories.

An unconditional modified-energy identity alone does not
yield uniform nodal $H^1$ stability or a mesh-uncoupled second-order fully
discrete error estimate when both convective velocity factors are extrapolated
explicitly, particularly on polygonal no-slip domains with solenoidal $H_0^1$
initial data and weakly divergence-free mixed finite elements.

Mixed finite element discretizations introduce two further analytical issues.
First, standard inf-sup stable pairs such as Taylor–Hood elements (originating
in @TaylorHood1973; see @GiraultRaviart1986 @BoffiBrezziFortin2013 and Section
3.6.2 of @John2016) enforce incompressibility only weakly, whereas
Scott–Vogelius pairs yield pointwise divergence-free velocities. On general
shape-regular two-dimensional triangulations, classical inf-sup stability
results hold for velocity degree $k>=4$ @ScottVogelius1985 @GuzmanScott2019
when the pressure space is suitably constrained at singular vertices, with
uniform inf-sup constants depending on a positive lower bound on the vertex
nondegeneracy parameter $Theta_"min"$; on three-triangle Alfeld refinements,
by contrast, the low-order $P_2$–$P_1^"disc"$ pair is uniformly inf-sup stable
@ArnoldQin1992 @GuzmanNeilan2018 (see @JLMNR2017 for mass conservation and
pressure-robustness). In the pointwise divergence-free regime, the discrete
quadratic error obeys $norm(B_h (d,d))_(-1,h)<=C norm(d)norm(d)_1$, which still
requires $H^1$ control but scales linearly in $norm(d)$ once a uniform nodal
$H^1$ bound is maintained. In weakly divergence-free spaces, the skew-symmetric
convective form retains the divergence correction $1/2 ((nabla dot a)b,c)$, so
the direct Hölder–Sobolev argument does not yield the same linear $L^2$ bound
because $H_0^1 (Omega)$ fails to embed into $L^infinity (Omega)$ in two
dimensions; we therefore work with
$norm(B_h (d,d))_(-1,h)<=C_epsilon norm(d)^(1-epsilon)norm(d)_1^(1+epsilon)$
for $0<epsilon<1$, and introduce an initial-layer splitting to close the
quadratic error inductively without linking $tau$ and $h$.

Second, temporal oscillations and initial-layer singularities complicate
pressure estimates for Crank–Nicolson discretizations @HeywoodRannacher1990.
Sonner and Richter @SonnerRichter2020 proved second-order midpoint pressure
estimates for smooth flows. With implicit Euler startup, their time-discrete
analysis also gives weighted second-order estimates without nonlocal
compatibility conditions. We discuss the regularity and sampling assumptions
in @sec-pressure. For higher-order BDF methods with mixed finite elements,
see @GarciaArchillaJohnNovo2026. With solenoidal $H_0^1$ initial data and
possibly singular forces, the pressure need not have a trace at $t=0$.
We therefore estimate interval means and integrals over time windows.

In this paper we analyze a fully discrete graded Crank–Nicolson–SAV finite
element method for solenoidal $H_0^1 (Omega)^2$ initial data. Both velocity
factors in the convective term are extrapolated explicitly, the prescribed
exponential SAV @LLS2022 supplies a joint modified-energy identity, and two
Rannacher-type backward Euler–SAV startup steps damp the initial layer on a
graded time mesh with exponent $3/4<alpha<1$ (and down to the critical endpoint
$alpha=3/4$ for pointwise divergence-free pairs). Eliminating the auxiliary
scalar reduces each step to two linear mixed Stokes solves sharing the same
velocity-independent symmetric saddle-point matrix. On the discrete solenoidal
velocity kernel the reduced operator $L_n=I+theta_n tau_n A_h$ is symmetric
positive definite ($theta_n=1$ on the two startup steps and
$theta_n=1/2$ thereafter). We first establish unique solvability and
unconditional joint energy stability for arbitrary positive step sizes
(@prop-energy). Our first main convergence theorem (@thm-original) then shows
that, under the graded-mesh hypotheses and for sufficiently small $tau$
independent of $h$, both weakly and pointwise divergence-free conforming mixed
pairs satisfy uniform nodal $H^1$ stability and the localized joint error bound
$max_(0<=j<=m) cal(E)^j+cal(D)_m<=C tau^4 sigma(t_m)^(4alpha-3)$, yielding the
total $L^2$ velocity error
$C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$ without any coupling
between $tau$ and $h$.

To establish these bounds, we form the consistency defects by averaging the
semidiscrete equations over each time step rather than expanding around the
midpoint; in the consistency analysis this avoids third time derivatives and
leaves only second time derivatives weighted by $sigma(t)^(-2)$, matching the
grading range $3/4<=alpha<1$ without a logarithmic loss at $alpha=3/4$ via
integrated Cauchy–Schwarz remainders. Because Crank–Nicolson dissipation
controls midpoint averages $overline(bold(e))_(bold(v))^n$ whereas explicit
convection evaluates past nodes, we sum the localized midpoint dissipation over
dyadic time blocks to obtain
$sum_(3<=n<=m, t_n>s) norm(overline(bold(e))_(bold(v))^n)_1<=C tau s^(alpha-1)$
for every $s>=t_2$ and $1<=m<=N$. Writing $mu=2alpha-3/2$, we have $mu>0$ when
$3/4<alpha<1$; splitting the alternating nodal recurrence at $s=2tau$ separates
each nodal error into an initial-layer component of size $O(tau^(2+mu))$ in
$L^2$ and a post-layer component of size $O(tau^alpha)$ in $H^1$, which closes
the weakly divergence-free quadratic error inductively for sufficiently small
$tau$ independent of $h$. At the critical endpoint $alpha=3/4$ ($mu=0$), that
positive-power margin vanishes, and our proof closes instead in the pointwise
divergence-free regime using the exact-divergence quadratic bound and a short
initial interval. Applying the same splitting across dyadic spectral bands of
$A_h$ with a frequency-dependent cutoff yields a mesh-independent $L^infinity$
bound on the temporal error and shows that uniform boundedness of the full
discrete Stokes and time-difference sum holds if and only if the weighted
initial convective load
$I_h=delta norm(B_h (bb(P)_h bold(v)^0,bb(P)_h bold(v)^0))^2$ remains uniformly
bounded. For a fixed unbounded initial velocity we prove the sharp order
$1+delta (ln(1/h))^(1/3)$ for this sum (@thm-rough). Tests on disjoint
annuli detect the part of convection that survives the discrete solenoidal
projection. A smooth comparison at the mesh scale gives the matching
upper bound. Over the solenoidal $H_0^1$ unit ball the sharp order is
$1+delta ln(1/h)$ (@thm-ball). The squared initial load has worst-case
order $ln(1/h)$, yet it is $o(ln(1/h))$ for every fixed datum.

We then extend the discretization to prescribed body forces using exact interval
averages on $J_n=(t_(n-1),t_n]$. Discrete energy stability accommodates finite
$L^2$-valued measures and impulses at arbitrary positive times, while under a
weighted regularity class covering singular loads such as $t^(-q) g$
($g in L^2 (Omega)^2$, $0<q<1/2$) we retain the velocity, scalar, $L^infinity$,
and initial-load estimates. Finally, mixed pressure recovery over the full
velocity space applies for arbitrary positive step sizes and weak or measure
loads; under the full-load convergence hypotheses of @thm-original or
@thm-forced and first-order pressure approximation, the time-integrated
primitive error is $O(h+tau^2)$ uniformly over arbitrary time intervals, and
under convex-domain $H^2$ Neumann regularity together with the spatial
approximation conditions $norm(A)_k<=C h$ and $epsilon_h<=C sqrt(h)$ (with
$epsilon_h=0$ in the pointwise divergence-free case), a Stokes boundary-trace
transfer bounds the step-weighted discrete $L^2$-in-time interval-mean error by
$O(sqrt(h)+tau)$, independently of $I_h$.

The paper is organized as follows. @sec-space sets up the functional spaces,
finite element hypotheses, and semidiscrete smoothing and spatial error
estimates. @sec-scheme defines the graded mesh, the CN–SAV scheme, its
unconditional energy dissipation identities, and the two-solve elimination.
@sec-main states the main velocity, maximum-norm, and strong-stability theorems.
@sec-consistency and @sec-error establish the time-averaged consistency bounds,
localized joint error estimate, nodal closure for both divergence regimes, and
history-controlled auxiliary bounds, and @sec-strong proves the spectral-band
$L^infinity$ bound and initial-load criterion. Forced problems and singular
loads are analyzed in @sec-force, and mixed pressure recovery and error
estimates in @sec-pressure. Numerical experiments with Taylor–Hood and
Scott–Vogelius elements appear in @sec-numerics, followed by conclusions and the
scope of the accompanying Lean formalization in @sec-conclusions, and the
self-contained weighted semidiscrete smoothing proof in @sec-appendix.

= Functional setting and spatial approximation <sec-space>

== Continuous problem and notation

Let $Omega subset RR^2$ be a bounded polygonal domain on which the stationary
Dirichlet Stokes problem admits the $H^2$ regularity estimate
$norm(bold(v))_(H^2)+norm(pi)_(H^1 slash RR)<=C norm(f)$; by the classical
result of Kellogg and Osborn @KelloggOsborn1976, this holds on every convex
polygon. With a prescribed body force $f$, the two-dimensional incompressible
Navier–Stokes equations read
$
  cases(
    partial_t bold(v) - Delta bold(v) + (bold(v) dot nabla)bold(v) + nabla p = f & "in " Omega times (0,T],
    nabla dot bold(v) = 0 & "in " Omega times (0,T],
    bold(v) = 0 & "on " partial Omega times (0,T],
    bold(v)(0)=bold(v)^0 & "in " Omega,
  )
$ <eq-pde>
for a fixed final time $T>0$. We carry out the velocity analysis for $f=0$
through @sec-strong and then extend the scheme and error estimates to nonzero
body forces in @sec-force. Define
$
  bold(X)=H_0^1 (Omega)^2, quad
  Q=L_0^2 (Omega), quad
  dot(bold(X))={bold(v) in bold(X): nabla dot bold(v)=0}.
$ <eq-spaces>
Throughout, we assume $bold(v)^0 in dot(bold(X))$; no additional $L^infinity$
regularity is required, so the subclass $dot(bold(X)) inter L^infinity (Omega)^2$
is included as a special case.

We denote by $(dot,dot)$ the $L^2 (Omega)$ inner product (for scalar, vector,
or tensor fields), by $norm(bold(v))=norm(bold(v))_(L^2)$ the $L^2$ norm, and
by $norm(bold(v))_1=norm(nabla bold(v))$ the $H^1$ seminorm, which is equivalent
to the full $H^1$ norm on $bold(X)$ by Poincaré's inequality. Generic positive
constants $C$ are independent of the spatial mesh size $h$ and the time steps
$tau_n$, though they may depend on $Omega$, $T$, $norm(bold(v)^0)_1$, the fixed
grading parameter, and the uniform spatial approximation and time-mesh
constants.

Following the standard mixed formulation @GiraultRaviart1986, we define for
$a,b,c in bold(X)$ the skew-symmetrized trilinear form
$
  b(a,b,c)
  =1/2 (( (a dot nabla)b,c)-((a dot nabla)c,b))
  =((a dot nabla)b,c)+1/2 ((nabla dot a)b,c).
$ <eq-trilinear>
By construction, $b(a,b,c)=-b(a,c,b)$ and $b(a,b,b)=0$ for all $a,b,c in bold(X)$,
and @eq-trilinear reduces to the standard convective form whenever $a$ is
pointwise divergence-free.

== Finite element assumptions

Let $bold(X)_h times Q_h subset bold(X) times Q$ be a fixed-degree conforming
mixed finite element family on shape-regular, quasi-uniform triangulations of
$Omega$ @GiraultRaviart1986 @BoffiBrezziFortin2013. We assume the following
properties uniformly in $h$:

+ *Inverse and inf-sup estimates.* Standard two-dimensional inverse
  inequalities hold on $bold(X)_h$ and $Q_h$, and the pair $(bold(X)_h,Q_h)$
  satisfies the discrete inf-sup condition with a constant bounded away from
  zero.
+ *Fortin approximation.* There exists a divergence-preserving projection
  $Pi_h:bold(X)->bold(X)_h$ satisfying
  $(nabla dot (Pi_h bold(v)-bold(v)),q_h)=0$ for every $q_h in Q_h$, together
  with
  $
    norm(bold(v)-Pi_h bold(v))+h norm(bold(v)-Pi_h bold(v))_1
    <=C h^s norm(bold(v))_(H^s), quad s=1,2.
  $ <eq-fortin-approx>
+ *Pressure approximation.* Every $pi in H^1 slash RR$ (identified with its
  mean-zero representative) admits an approximant $pi_h in Q_h$ such that
  $norm(pi-pi_h)<=C h norm(pi)_(H^1 slash RR)$. When the discrete velocity
  kernel is pointwise divergence-free, the velocity analysis does not require
  this property.

Let the discrete divergence-free subspace be
$ dot(bold(X))_h={bold(v)_h in bold(X)_h:(nabla dot bold(v)_h,q_h)=0 " for every " q_h in Q_h}. $ <eq-Vh>
Whenever the divergence inclusion
$ nabla dot bold(X)_h subset Q_h $ <eq-original-divergence-inclusion>
holds, taking $q_h=nabla dot bold(v)_h$ shows that
$dot(bold(X))_h subset dot(bold(X))$. We use the skew form @eq-trilinear in
both divergence regimes. As canonical examples, the continuous triangular
Taylor–Hood $P_2$–$P_1$ pair (originating in @TaylorHood1973; see
@BoffiBrezziFortin2013 and Section 3.6.2 of @John2016) enforces the divergence
constraint weakly. On arbitrary-dimensional triangulations in which every
simplex has an interior vertex, a Fortin operator was constructed in
@DieningStornTscherpel2022; however, that interior-vertex hypothesis excludes
corner triangles whose three vertices all lie on $partial Omega$, such as the
southeast and northwest corner elements of the uniform southwest–northeast
triangulations used in @sec-numerics. The construction in Section 5 of
Chen @Chen2014 covers these corners on our $m times m$ grids with $m>=2$.
The resulting Fortin operator $F:bold(X)->bold(X)_h$ preserves discrete
divergence pairings and is stable in both $L^2$ and $H^1$. To obtain a
divergence-preserving _projection_ $Pi_h$ satisfying @eq-fortin-approx, let
$Pi_h^"SZ":bold(X)->bold(X)_h$ be the quadratic Scott–Zhang quasi-interpolation
projection preserving homogeneous Dirichlet boundary conditions
@ScottZhang1990, and set $Pi_h=Pi_h^"SZ"+F(I-Pi_h^"SZ")$. Then $Pi_h v_h=v_h$
for every $v_h in bold(X)_h$, and for every $v in bold(X)$ and $q_h in Q_h$,
$
  (nabla dot Pi_h v,q_h)
  =(nabla dot Pi_h^"SZ" v,q_h)+(nabla dot F(I-Pi_h^"SZ")v,q_h)
  =(nabla dot v,q_h),
$
or equivalently $(nabla dot (I-Pi_h)v,q_h)=0$. Writing
$(I-Pi_h)v=(I-F)(I-Pi_h^"SZ")v$, the $L^2$ and $H^1$ stability of $F$ together
with the approximation bounds of $Pi_h^"SZ"$ yield
$norm(v-Pi_h v)+h norm(v-Pi_h v)_1<=C(norm(v-Pi_h^"SZ" v)+h norm(v-Pi_h^"SZ" v)_1)<=C h^s norm(v)_(H^s)$
for $s=1,2$. For pointwise divergence-free discretizations satisfying
@eq-original-divergence-inclusion, classical inf-sup stability results on
general shape-regular two-dimensional triangulations are established for
velocity degree $k>=4$ @ScottVogelius1985 @GuzmanScott2019, with the pressure
space constrained at singular vertices and uniform inf-sup constants depending
on a positive lower bound on the vertex nondegeneracy parameter $Theta_"min"$.

On Alfeld refinements in dimension $d$, Corollary 6.2 of @GuzmanNeilan2018
gives inf-sup stability of $P_k$–$P_(k-1)^"disc"$ for $k>=d$. In two
dimensions the lowest degree covered is $k=2$, giving the
$P_2$–$P_1^"disc"$ pair on the three-triangle split @ArnoldQin1992 @JLMNR2017.
For this pair, the refined meshes inherit shape regularity and
quasi-uniformity from the macro-meshes. Polynomial inverse estimates and
first-order pressure approximation in $Q_h$ follow directly. We define
$Pi_h:bold(X)->bold(X)_h$ as the discrete divergence-constrained $H_0^1$
projection with multiplier $lambda_h in Q_h$. For all
$(w_h,q_h) in bold(X)_h times Q_h$ it satisfies
#unnum[
  $
    (nabla Pi_h v,nabla w_h)-(lambda_h,nabla dot w_h) &=(nabla v,nabla w_h), \
    (nabla dot (Pi_h v-v),q_h) &=0.
  $
]
By discrete inf-sup stability one can add a correction of $H^1$ seminorm at
most $C norm(v-Pi_h^"SZ" v)_1$ to the Scott–Zhang interpolant to match the
discrete divergence of $v$. Best approximation under this constraint gives
$norm(v-Pi_h v)_1<=C norm(v-Pi_h^"SZ" v)_1<=C h^(s-1) norm(v)_(H^s)$
for $s=1,2$. For $e=v-Pi_h v$, let $(z,xi)$ solve the continuous Dirichlet
Stokes problem with load $e$. Since $Pi_h z in dot(bold(X))_h$ and
$(nabla dot e,q_h)=0$, we obtain
$norm(e)^2=(nabla e,nabla(z-Pi_h z))-(xi-xi_h,nabla dot e)<=C h norm(e)_1 norm(e)$
by Stokes regularity and first-order approximation of $xi$ by $xi_h in Q_h$.
This proves @eq-fortin-approx for the Alfeld pair.

For solenoidal $v in H^2 inter bold(X)$ and $pi in H^1 slash RR$, the velocity
component $R_h (v,pi) in dot(bold(X))_h$ of the mixed Stokes projection is
defined by requiring $e=v-R_h (v,pi)$ to satisfy
$
  (nabla e,nabla w_h)=(pi,nabla dot w_h), quad w_h in dot(bold(X))_h.
$
We verify that
$
  norm(e)+h norm(e)_1<=C h^2 (norm(v)_(H^2)+norm(pi)_(H^1 slash RR)).
$ <eq-stokes-approx>
To obtain the $H^1$ bound, take $w_h=Pi_h v-R_h (v,pi)$, subtract $pi_h$ from
$pi$ in the divergence pairing, and apply @eq-fortin-approx, which yields
$norm(w_h)_1<=norm(Pi_h v-v)_1+C norm(pi-pi_h)$ and hence the gradient estimate.
For the $L^2$ bound, a standard Aubin–Nitsche duality argument lets $(z,xi)$
solve the continuous Stokes problem with right-hand side $e$. Since
$nabla dot e$ is orthogonal to $Q_h$ and $Pi_h z in dot(bold(X))_h$, we have
$
  norm(e)^2 & =(nabla e,nabla(z-Pi_h z))-(xi-xi_h,nabla dot e) \
            & quad +(pi-pi_h,nabla dot (Pi_h z-z)) \
            & <= C (h norm(e)_1+h^2 norm(pi)_(H^1 slash RR))norm(e),
$
where $xi_h in Q_h$ approximates $xi$ and Stokes regularity controls
$norm(z)_(H^2)+norm(xi)_(H^1 slash RR)<=C norm(e)$. In a pointwise
divergence-free kernel all pressure terms vanish identically. If
@eq-stokes-approx is known directly for Stokes solutions, the velocity
analysis needs only $s=1$ in @eq-fortin-approx and no separate pressure
approximation assumption. In particular, for every
$z in dot(bold(X)) inter H^2 (Omega)^2$, the pair $(z,0)$ solves the
Dirichlet Stokes problem with load $-Delta z$. Thus
$Z_h z:=R_h (z,0) in dot(bold(X))_h$ satisfies
$norm(z-Z_h z)+h norm(z-Z_h z)_1<=C h^2 norm(z)_(H^2)$.

Let $bb(P)_h:L^2 (Omega)^2->dot(bold(X))_h$ be the $L^2$-orthogonal projection,
and define the discrete Stokes and convection operators on $dot(bold(X))_h$ by
$
  (A_h bold(v)_h,bold(w)_h)=(nabla bold(v)_h,nabla bold(w)_h), quad
  (B_h (a_h,b_h),bold(w)_h)=b(a_h,b_h,bold(w)_h).
$ <eq-operators>
Thus $B_h$ is simply the discrete Riesz representative of the mixed trilinear
form $b$, allowing the weak formulation to be written compactly in
$dot(bold(X))_h$ while retaining the divergence correction in @eq-trilinear for
weakly divergence-free pairs. We also introduce the discrete dual norm
$
  norm(f)_(-1,h)
  =sup_(0!=bold(v)_h in dot(bold(X))_h) abs(lr(⟨f,bold(v)_h⟩))/norm(bold(v)_h)_1,
$ <eq-dual>
for which $norm(A_h bold(v)_h)_(-1,h)=norm(bold(v)_h)_1$. Under the spatial
assumptions above, the $L^2$ projection is $H^1$-stable on $dot(bold(X))$,
$ norm(bb(P)_h bold(v))_1<=C norm(bold(v))_1, quad bold(v) in dot(bold(X)), $ <eq-Ph-stable>
and the inverse inequalities
$
  norm(bold(v)_h)_1<=C h^(-1)norm(bold(v)_h), quad
  norm(A_h bold(v)_h)<=C h^(-1)norm(bold(v)_h)_1<=C h^(-2)norm(bold(v)_h)
$ <eq-inverse>
hold on $dot(bold(X))_h$. Here @eq-Ph-stable follows by comparing
$bb(P)_h bold(v)$ with the Fortin interpolant $bold(v)_I=Pi_h bold(v) in dot(bold(X))_h$,
noting that $norm(bb(P)_h bold(v)-bold(v)_I)<=norm(bold(v)-bold(v)_I)$, and
applying @eq-inverse together with @eq-fortin-approx.

#statement([Lemma], title: [Discrete interpolation and convection estimates])[
  Under the spatial hypotheses above, every $bold(v)_h in dot(bold(X))_h$
  satisfies the discrete Gagliardo–Nirenberg inequalities
  $
    norm(nabla bold(v)_h)_(L^4)
    <=C norm(bold(v)_h)_1^(1/2)norm(A_h bold(v)_h)^(1/2), quad
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/2)norm(A_h bold(v)_h)^(1/2).
  $ <eq-discrete-GN>
  Moreover, for all $a,b,d,x in dot(bold(X))_h$,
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
  Finally, for any fixed $0<epsilon<1$ and $r=2/(1-epsilon)$,
  $
    norm(B_h (a,b))_(-1,h)+norm(B_h (b,a))_(-1,h)
    & <=C_epsilon norm(a)_(L^r)norm(b)_1 \
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon norm(b)_1.
  $ <eq-B-product>
] <lem-discrete>

#proof[
  We adapt the discrete interpolation argument in Lemma 3.2 of @LMW2021 so as to
  avoid any $L^infinity$-stability assumption on the finite element projections.
  Let $(z,xi)$ solve the stationary Dirichlet Stokes problem with load
  $A_h bold(v)_h$; by @eq-operators, its mixed Stokes projection has velocity
  $R_h (z,xi)=bold(v)_h$. Writing $D=norm(A_h bold(v)_h)$, Stokes regularity,
  @eq-stokes-approx, and @eq-inverse yield
  $
    norm(z)_(H^2)<=C D, quad norm(z-bold(v)_h)_1<=C h D, quad
    norm(z)_1<=norm(bold(v)_h)_1+C h D<=C norm(bold(v)_h)_1.
  $
  Denote by $P_0$ the elementwise mean operator. It is contractive on $L^4$ and
  satisfies $norm(nabla z-P_0 nabla z)<=C h D$ by the local Poincaré inequality.
  Applying the elementwise polynomial inverse inequality to
  $nabla bold(v)_h-P_0 nabla z$, summing over elements, and invoking continuous
  interpolation gives
  $
    norm(nabla bold(v)_h)_(L^4)
    & <=norm(nabla z)_(L^4)+C h^(-1/2)norm(nabla bold(v)_h-P_0 nabla z) \
    & <=C norm(z)_1^(1/2)D^(1/2)+C h^(1/2)D
    <=C norm(bold(v)_h)_1^(1/2)D^(1/2).
  $
  For the $L^infinity$ bound, the two-dimensional Gagliardo–Nirenberg inequality
  and the estimate just proved imply
  $
    norm(bold(v)_h)_(L^infinity)
    <=C norm(bold(v)_h)^(1/3)norm(nabla bold(v)_h)_(L^4)^(2/3)
    <=C norm(bold(v)_h)^(1/3)norm(bold(v)_h)_1^(1/3)norm(A_h bold(v)_h)^(1/3),
  $
  which yields the second inequality of @eq-discrete-GN upon using
  $norm(bold(v)_h)_1^2=(A_h bold(v)_h,bold(v)_h)<=norm(A_h bold(v)_h)norm(bold(v)_h)$.

  The dual bound @eq-B111 follows directly from the Sobolev embedding
  $H_0^1 (Omega) arrow.hook L^4 (Omega)$ and the skew form @eq-trilinear.
  For @eq-B-linear, writing
  $
    b(d,x,bold(v))
    =1/2 (((d dot nabla)x,bold(v))-((d dot nabla)bold(v),x))
  $
  and applying Hölder's inequality bounds the two terms by
  $C norm(d)(norm(nabla x)_(L^4)+norm(x)_(L^infinity))norm(bold(v))_1$,
  while integrating by parts in the reverse order gives
  $
    b(x,d,bold(v))=-((x dot nabla)bold(v),d)-1/2 ((nabla dot x)bold(v),d).
  $
  Hence @eq-B-linear holds even with the sum of the two individual dual norms on
  the left-hand side, and both pairing estimates remain valid for continuous
  arguments in $bold(X)$ whenever the right-hand side is finite. The $L^2$
  bound @eq-B-L2 then follows from
  $
    norm(B_h (a,b))+norm(B_h (b,a))
    <=C (norm(a)_(L^4)norm(nabla b)_(L^4)
      +norm(a)_1 norm(b)_(L^infinity))
  $
  together with @eq-discrete-GN.

  Finally, to prove @eq-B-product, apply the same two identities with $d=a$ and
  $x=b$, and set $q=2/epsilon$ so that $1/r+1/2+1/q=1$. Terms carrying a
  gradient on $b$ are bounded by $C norm(a)_(L^r) norm(b)_1 norm(bold(v))_(L^q)$,
  and terms carrying a gradient on $bold(v)$ by
  $C norm(a)_(L^r) norm(b)_(L^q) norm(bold(v))_1$. Invoking the embedding
  $H_0^1 (Omega) arrow.hook L^q (Omega)$ together with two-dimensional
  interpolation for $norm(a)_(L^r)$ completes the proof; keeping $epsilon>0$
  avoids the borderline failure of $H_0^1 (Omega) arrow.hook L^infinity (Omega)$
  in two dimensions.
]

== Semidiscrete solution and initial-layer estimates

Let $bold(v)_h (t) in dot(bold(X))_h$ denote the exact solution of the spatially
semidiscrete finite element problem
$
  partial_t bold(v)_h (t)+A_h bold(v)_h (t)
  +B_h (bold(v)_h (t),bold(v)_h (t)) & =0, \
                       bold(v)_h (0) & =bb(P)_h bold(v)^0,
$ <eq-semidiscrete>
and associate to it the prescribed exponential auxiliary variable
$ S_h (t)=exp(-t/T). $ <eq-scalar-exact>
Because skew symmetry gives $b(bold(v)_h (t),bold(v)_h (t),bold(v)_h (t))=0$,
the scalar variable satisfies the trivial evolution law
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
      norm(partial_(t t) bold(v)_h (t))_1<=C sigma(t)^(-2), quad 0<t<=T,
    $ <eq-smoothing-high>
    with constants independent of $h$.
  ] <lem-smoothing>
]

These weighted smoothing estimates reflect the parabolic initial layer for
$H^1$ data @HeywoodRannacher1982 @HeywoodRannacher1988; the two $H^1$
time-derivative bounds in @eq-smoothing-high also appear in Lemma 2.2 of
@LMW2021. A self-contained weighted energy proof accommodating the
skew-symmetric divergence correction on weakly divergence-free spaces is
provided in @sec-appendix, without assuming any $h$-uniform bound on
$partial_t bold(v)_h (0)$ or $A_h bold(v)_h (0)$.

#statement([Lemma], title: [Semidiscrete spatial error])[
  Under the stated spatial approximation and Stokes regularity hypotheses,
  $
    norm(bold(v)(t)-bold(v)_h (t))+h norm(bold(v)(t)-bold(v)_h (t))_1
    <=C h^2 sigma(t)^(-1/2), quad 0<t<=T.
  $ <eq-spatial-error>
] <lem-spatial>

#proof[
  Hill and Süli (Theorem 4.5 of @HillSuli2000) established this bound on convex
  polygons under their approximation hypotheses. Here we give a direct proof
  relying only on the Stokes estimate in @sec-space.

  *Step 1 (Continuous regularity bounds).* Write $u=bold(v)$, $U=bold(v)_h$,
  $F=(u dot nabla)u$, and $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$.
  We first verify that on $0<t<=T$ the continuous solution satisfies
  $
    norm(u)_1+t^(1/2) (norm(u)_(H^2)+norm(u_t))
    +t norm(u_t)_1+t^(3/2) norm(u_(t t))<=C.
  $ <eq-continuous-weights>
  We apply the weighted energy argument of @sec-appendix through
  @eq-app-eta-L2 to the Galerkin approximations spanned by the first Stokes
  eigenfunctions. Their
  projections contract the $H^1$ seminorm and the discrete Stokes operator
  coincides with the continuous one, so standard interpolation and Stokes
  regularity yield @eq-discrete-GN. This provides uniform bounds on the
  approximations; absorption in the momentum equation then gives the $H^2$
  bound exactly as at the end of @sec-appendix. The bounds in
  $L^infinity (0,T;H_0^1)$ and @eq-app-y-integral imply precompactness in
  $C([0,T];L^2)$ via spatial compactness and equicontinuity, and interpolation
  with the $L^2 (0,T;H^2)$ bound yields strong convergence along a subsequence
  in $L^2 (0,T;H^1)$. This passes the convective term against every Stokes
  eigenfunction and identifies the initial condition; uniqueness follows from
  the difference energy estimate as in @eq-app-linear-energy, and weak
  compactness on subintervals bounded away from zero gives
  @eq-continuous-weights almost everywhere. On any compact positive-time
  subinterval, repeating the same spectral argument through @eq-app-eta-H1
  bounds $u_t$ in $L^infinity (H^2)$ and $u_(t t)$ in
  $L^infinity (H^1) inter L^2 (H^2)$, whence the twice-differentiated equation
  gives $u_(t t t) in L^2 (L^2)$. Consequently $u_(t t)$ is continuous in $L^2$
  and $u_t$ is continuous in $H^1$ on $(0,T]$, extending across $T$ by
  considering the unforced evolution on a slightly longer interval.

  By interpolation and @lem-smoothing, $M(u)+M(U)<=C t^(-1/4)$. Set
  $g=-u_t-F$, retaining the full right-hand side of the Stokes system. Since
  $norm(F')<=C M(u) norm(u_t)_1$, @eq-continuous-weights gives
  $
    norm(g(t))<=C t^(-1/2), quad norm(g'(t))<=C t^(-3/2).
  $
  Let $K$ be the continuous Dirichlet Stokes velocity solution operator on $L^2$
  loads (so that $K g=u$), and set $K_h=A_h^(-1)bb(P)_h$. If $(u_g,p_g)$ is the
  continuous Stokes solution for a load $g$, testing with any
  $w_h in dot(bold(X))_h$ gives
  $
    (nabla K_h g,nabla w_h)=(g,w_h)
    =(nabla u_g,nabla w_h)-(p_g,nabla dot w_h),
  $
  so $K_h g=R_h (u_g,p_g)$ retains the pressure contribution for weakly
  divergence-free spaces. Stokes regularity, @eq-stokes-approx, and best
  $L^2$ approximation therefore imply $norm(K_h-bb(P)_h K)_(L^2 arrow L^2)<=C h^2$.

  *Step 2 (Time integration of the projection error).* Define
  $r=(K_h-bb(P)_h K)g$ and $d=U-bb(P)_h u$. Then
  $
    d'+A_h d=A_h r+bb(P)_h F-B_h (U,U), quad d(0)=0, \
    norm(r(t))+t norm(r'(t))<=C h^2 t^(-1/2).
  $
  The time-derivative bound supplies a locally absolutely continuous
  representative of $g$ on $(0,T]$, so $u=K g$ is continuous in $H^2$, $r$ is
  continuous in $L^2$, and $F'$ and $g'$ are continuous in $L^2$ at positive
  times. Writing $E_h (s)=exp(-s A_h)$ in the mild representation of $d$ and
  integrating by parts only on the second half-interval $(t/2,t)$, we find
  $
    & integral_0^t A_h E_h (t-s) r(s) dif s \
    & quad = integral_0^(t/2) A_h E_h (t-s) r(s) dif s
      +r(t)-E_h (t/2) r(t/2)-integral_(t/2)^t E_h (t-s) r'(s) dif s.
  $
  Using the analytic semigroup smoothing bound $norm(A_h E_h (s))<=C/s$, the
  $L^2$ norm of this expression is bounded by
  $C h^2 (t^(-1) integral_0^(t/2) s^(-1/2) dif s+t^(-1/2)
  +integral_(t/2)^t s^(-3/2) dif s)<=C h^2 t^(-1/2)$.

  *Step 3 (Nonlinear perturbation and $H^1$ error).* Let $e=U-u$. Pairing the
  convective difference with $w_h in dot(bold(X))_h$ yields
  $-b(e,u,w_h)-b(U,e,w_h)$, whose discrete dual norm is at most
  $C t^(-1/4)norm(e)$ by the individual pairing estimates in the proof of
  @eq-B-linear. Since spectral calculus gives
  $norm(E_h (s)z)<=C s^(-1/2)norm(z)_(-1,h)$, adding
  $norm(u-bb(P)_h u)<=C h^2 t^(-1/2)$ yields the Volterra inequality
  $
    norm(e(t))<=C h^2 t^(-1/2)
    +C integral_0^t (t-s)^(-1/2)s^(-1/4)norm(e(s)) dif s.
  $
  Setting $Z(t)=sup_(0<s<=t) s^(1/2)norm(e(s))$ and rescaling the integral to
  $(0,1)$ gives $Z(t)<=C h^2+C t^(1/4) Z(t)$, since
  $integral_0^1 (1-r)^(-1/2)r^(-3/4) dif r<infinity$. Absorbing the last term
  controls $Z(t)$ up to a fixed positive time $t_*$. For $t>=t_*$, the integral
  over $(0,t_*)$ is $O(h^2)$ and $s^(-1/4)$ is bounded on $(t_*,t)$; iterating
  the inequality once convolves $s^(-1/2)$ with itself (yielding the constant
  $pi$), after which Gronwall's inequality gives $Z(T)<=C h^2$. Finally,
  applying @eq-stokes-approx to the Stokes load $g(t)$ gives
  $norm(u-K_h g)+h norm(u-K_h g)_1<=C h^2 t^(-1/2)$; applying @eq-inverse to
  $U-K_h g$ and combining with the projection error completes the gradient
  bound.
]

= The graded CN–SAV method <sec-scheme>

== Time mesh and extrapolation

Consider a partition $0=t_0<t_1<dots<t_N=T$ with local step sizes
$tau_n=t_n-t_(n-1)$ and maximum step size $tau=max_(1<=n<=N) tau_n$. Fix a
grading exponent $alpha$ and associated parameter $kappa$ satisfying
$ 3/4<=alpha<1, quad kappa=1/(1-alpha)>=4. $ <eq-alpha>
At the critical endpoint $alpha=3/4$ we require $dot(bold(X))_h subset dot(bold(X))$,
whereas for $3/4<alpha<1$ either divergence regime is permitted. We assume that
the time mesh satisfies
$
  tau_1=tau_2=delta asymp T(tau/T)^kappa, quad
  tau_n asymp tau(t_(n-1)/T)^alpha quad (n>=3),
$ <eq-grading>
with uniformly bounded adjacent step ratios $tau_n/tau_(n-1)$ and comparable
consecutive nodes $t_n asymp t_(n-1) asymp t_(n-2)$ for $n>=3$. Here and
throughout, $a asymp b$ denotes two-sided inequalities with positive constants
independent of $N$, $tau$ and $h$. The grading condition @eq-grading and
node comparability also bound the reciprocal step ratios $tau_(n-1)/tau_n$ (using
$tau delta^alpha asymp delta$ at $n=3$).

For practical computation, an explicit graded mesh satisfying these conditions
is given by
$ a_n=1+(n-2)/kappa, quad D_N=1+a_N^kappa, quad delta=T/D_N, $
$
  t_0=0, quad t_1=delta, quad
  t_n=delta(1+a_n^kappa) quad (2<=n<=N).
$ <eq-explicit-grid>
This construction terminates exactly at $T$ with $tau_1=tau_2=delta$, avoiding
any truncated final step. By the mean value theorem,
$tau_n=delta xi_n^(kappa-1)$ for some $xi_n in (a_(n-1),a_n)$ when $n>=3$. The
third step satisfies $tau_3/tau_2=(1+1/kappa)^kappa-1 in (1,exp(1)-1)$, while
for $n>=4$ translating the integral of $x^(kappa-1)$ between adjacent intervals
of length $1/kappa$ shows that the pointwise ratio
$(1+1/(kappa x))^(kappa-1)$ lies in $[1,exp(1))$ for $x>=1$, whence
$1<=tau_n/tau_(n-1)<exp(1)$. Setting $tau_*=T D_N^(-1/kappa)$ yields
$tau_n asymp tau_*(t_(n-1)/T)^alpha$ and $tau asymp tau_* asymp T/N$, confirming
@eq-grading with constants depending only on $kappa$.

For any grid sequence $q^n$, define the backward difference quotient, midpoint
average, local step ratio, step midpoint, and linear midpoint extrapolation by
$
  overline(partial)_tau q^n=(q^n-q^(n-1))/tau_n, quad
  overline(q)^n=(q^n+q^(n-1))/2,
$
$
  r_n=tau_n/tau_(n-1), quad overline(t)_n=(t_n+t_(n-1))/2, quad
  tilde(q)^n=(1+r_n/2)q^(n-1)-(r_n/2)q^(n-2) quad (n>=3).
$ <eq-time-notation>
The same difference, averaging, and extrapolation notation applies to exact
semidiscrete samples, which retain their explicit time arguments:
$
  overline(partial)_tau bold(v)_h (t_n)
  =(bold(v)_h (t_n)-bold(v)_h (t_(n-1)))/tau_n, \
  overline(bold(v))_h (t_n)
  =(bold(v)_h (t_n)+bold(v)_h (t_(n-1)))/2, \
  tilde(bold(v))_h (t_n)
  =(1+r_n/2)bold(v)_h (t_(n-1))-(r_n/2)bold(v)_h (t_(n-2)),
$
with $overline(S)_h (t_n)$ and $overline(partial)_tau S_h (t_n)$ defined
analogously from $S_h (t)$. For brevity, we set
$beta_n=1/exp(-t_n/T)$ for $n=1,2$ and
$beta_n=1/exp(-overline(t)_n/T)$ for $n>=3$.

== Two startup steps and the Crank–Nicolson steps

Starting from $bold(v)_h^0=bb(P)_h bold(v)^0$ and $S_h^0=1$, we damp the
initial layer with two Rannacher-type backward Euler–SAV startup steps
(combining the two-step backward Euler startup idea of @Rannacher1984 with the
prescribed exponential auxiliary variable of @LLS2022 on the graded startup
step $delta$):
$
  cases(
    overline(partial)_tau bold(v)_h^n+A_h bold(v)_h^n+frac(S_h^n, exp(-t_n/T)) B_h (bold(v)_h^(n-1),bold(v)_h^(n-1))=0,
    overline(partial)_tau S_h^n+S_h^n/T=frac(b(bold(v)_h^(n-1),bold(v)_h^(n-1),bold(v)_h^n), exp(-t_n/T)),
  ) quad n=1,2.
$ <eq-startup>
For $n>=3$, we advance by the linearly extrapolated Crank–Nicolson–SAV scheme:
$
  cases(
    overline(partial)_tau bold(v)_h^n+A_h overline(bold(v))_h^n
    +frac(overline(S)_h^n, exp(-overline(t)_n/T)) B_h (tilde(bold(v))_h^n,tilde(bold(v))_h^n)=0,
    overline(partial)_tau S_h^n+overline(S)_h^n/T
    =frac(b(tilde(bold(v))_h^n,tilde(bold(v))_h^n,overline(bold(v))_h^n), exp(-overline(t)_n/T)).
  )
$ <eq-CN>
Because every argument of $B_h$ is computed from previous time levels, each
step is a coupled linear system for $(bold(v)_h^n,S_h^n) in dot(bold(X))_h times RR$.
For weakly divergence-free pairs, every appearance of $b$ and $B_h$ uses the
skew form @eq-trilinear.

#statement([Proposition], title: [Solvability and unconditional joint energy stability])[
  The scheme @eq-startup–@eq-CN admits a unique solution for every positive
  step sequence and every $h>0$. Let $E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$.
  At the startup steps ($n=1,2$),
  $
    E^n-E^(n-1)
    +norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2 \
    +2tau_n norm(bold(v)_h^n)_1^2+(2tau_n)/T abs(S_h^n)^2=0,
  $ <eq-energy-BE>
  and at the Crank–Nicolson steps ($n>=3$),
  $
    E^n-E^(n-1)
    +2tau_n norm(overline(bold(v))_h^n)_1^2
    +(2tau_n)/T abs(overline(S)_h^n)^2=0.
  $ <eq-energy-CN>
  In particular, $E^n<=E^0$ holds unconditionally without any step-ratio or
  mesh restriction.
] <prop-energy>

#proof[
  At a startup step, testing the velocity equation with $2tau_n bold(v)_h^n$,
  multiplying the scalar equation by $2tau_n S_h^n$, and adding causes the two
  convective terms to cancel identically; the polarization identity
  $2(a-b,a)=norm(a)^2-norm(b)^2+norm(a-b)^2$ then yields @eq-energy-BE. At a
  Crank–Nicolson step, testing instead with $2tau_n overline(bold(v))_h^n$ and
  $2tau_n overline(S)_h^n$ and applying
  $2(a-b,(a+b)/2)=norm(a)^2-norm(b)^2$ yields @eq-energy-CN.

  For uniqueness, subtracting two putative solutions sharing the same history
  gives endpoint differences $(W,Z)$ satisfying, by the same cancellation,
  $ tau_n^(-1) (norm(W)^2+Z^2)+theta_n norm(W)_1^2+(theta_n/T) Z^2=0, $
  where $theta_n=1$ for $n=1,2$ and $theta_n=1/2$ for $n>=3$. Thus $W=0$ and $Z=0$,
  so the finite-dimensional square linear system is invertible and existence
  follows as well.
]

== An implementation with two Stokes solves

Eliminating the auxiliary scalar reduces each step to two linear Stokes solves
with no nonlinear iteration. With $theta_n=1$ for $n=1,2$ and $theta_n=1/2$ for
$n>=3$, define the stage values
$
  Q_n=theta_n bold(v)_h^n+(1-theta_n)bold(v)_h^(n-1), quad
  Sigma_n=theta_n S_h^n+(1-theta_n)S_h^(n-1),
$
set $Y_n=bold(v)_h^(n-1)$ at startup and $Y_n=tilde(bold(v))_h^n$ for $n>=3$,
and let $G_n=B_h (Y_n,Y_n)$. Introducing
$
  L_n=I+theta_n tau_n A_h, quad
  a=L_n^(-1) bold(v)_h^(n-1), quad d=L_n^(-1) G_n,
$
we recover the stage scalar and velocity explicitly via
$
  Sigma_n=
  (S_h^(n-1)+theta_n tau_n beta_n (G_n,a)) /
  (1+theta_n tau_n/T+(theta_n tau_n beta_n)^2 (G_n,d)), quad
  Q_n=a-theta_n tau_n beta_n Sigma_n d,
$ <eq-elimination>
followed by $bold(v)_h^n=(Q_n-(1-theta_n)bold(v)_h^(n-1))/theta_n$ and
$S_h^n=(Sigma_n-(1-theta_n)S_h^(n-1))/theta_n$. Since $(G_n,L_n^(-1) G_n)>=0$, the denominator is bounded below by
$1+theta_n tau_n/T>0$. Here $L_n=I+theta_n tau_n A_h$ is the symmetric positive
definite reduced operator on the discrete solenoidal kernel $dot(bold(X))_h$
(which can be formed directly as a symmetric positive definite velocity system
when an explicit kernel basis is available, as in the HCT construction of
@sec-numerics). In a standard mixed finite element implementation on
$bold(X)_h times Q_h$, each application of $L_n^(-1)$ is realized by solving a
linear mixed Stokes saddle-point system coupling velocity and pressure via the
velocity mass, $theta_n tau_n$-scaled stiffness, and discrete divergence blocks
(symmetric and indefinite under the sign convention of @eq-press-solves, and
independent of the extrapolated velocity $Y_n$). The two right-hand sides
within a step share the same system matrix. Its factorization can be reused
across steps whenever $theta_n tau_n$ is unchanged. At the transition from
the second startup step to the first Crank–Nicolson step, this happens
precisely when $tau_3=2tau_2$, since $theta_2=1$ and $theta_3=1/2$. All pairings
involving $G_n$ are assembled directly from the trilinear form without forming
the Riesz representative $B_h (Y_n,Y_n)$ explicitly.

= Main error and stability results <sec-main>

Define the temporal velocity and scalar errors and their combined squared $L^2$
norm by
$
  bold(e)_(bold(v))^n=bold(v)_h (t_n)-bold(v)_h^n, quad e_S^n=S_h (t_n)-S_h^n, \
  cal(E)^n=norm(bold(e)_(bold(v))^n)^2+abs(e_S^n)^2,
$ <eq-error-def>
so that $bold(e)_(bold(v))^0=0$ and $e_S^0=0$.

#statement([Theorem], title: [Temporal error and nodal stability without mesh coupling])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$,
  and the time-mesh assumptions @eq-alpha–@eq-grading with uniformly bounded
  adjacent step ratios and comparable consecutive nodes. At the critical
  endpoint $alpha=3/4$, assume additionally that
  $dot(bold(X))_h subset dot(bold(X))$. Then there exist constants $tau_0>0$
  and $C>0$, depending only on the fixed data and the approximation and grading
  constants, such that for all $0<tau<=tau_0$ and every admissible spatial mesh,
  $
    max_(0<=n<=N) norm(bold(v)_h^n)_1<=C, quad
    sum_(n=3)^N tau_n norm(tilde(bold(v))_h^n)_1^2<=C.
  $ <uc-nodal-stability>
  With the accumulated error dissipation ($1<=m<=N$, empty sums taken as zero)
  $
    cal(D)_m & =sum_(n=1)^(min(2,m)) tau_n
      lr((norm(bold(e)_(bold(v))^n)_1^2+frac(1, T)abs(e_S^n)^2)) \
    & quad +sum_(n=3)^m tau_n
      lr((norm(overline(bold(e))_(bold(v))^n)_1^2
          +frac(1, T)abs(overline(e)_S^n)^2)),
  $ <uc-dissipation>
  the localized joint error estimate
  $
    max_(0<=j<=m) cal(E)^j+cal(D)_m<=C tau^4 sigma(t_m)^(4alpha-3)
  $ <uc-local-error>
  holds for every $1<=m<=N$. Consequently, at every positive-time node
  $1<=n<=N$,
  $
    & norm(bold(v) (t_n)-bold(v)_h^n)
      <=C h^2 sigma(t_n)^(-1/2)
      +C tau^2 sigma(t_n)^(2alpha-3/2), \
    & abs(exp(-t_n/T)-S_h^n)
      <=C tau^2 sigma(t_n)^(2alpha-3/2),
  $ <uc-total-error>
  and the discrete time differences satisfy
  $
    max_(1<=n<=N) lr(
      (norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
        +abs(overline(partial)_tau S_h^n))
    )<=C.
  $ <uc-time-stability>
  No coupling between $tau$ and $h$ is required.
] <thm-original>

#statement([Theorem], title: [Maximum norm and a criterion for strong stability])[
  Under the hypotheses of @thm-original, for sufficiently small $tau$
  independent of $h$, both divergence regimes satisfy
  $
    max_(1<=n<=N) norm(bold(e)_(bold(v))^n)_(L^infinity)
    + max_(1<=n<=N) sigma(t_n)^(1/4) norm(bold(v)_h^n)_(L^infinity)<=C.
  $ <eq-main-nodes>
  Define the initial convective load and its weighted squared norm by
  $
    G_1=B_h (bb(P)_h bold(v)^0,bb(P)_h bold(v)^0), quad
    I_h=delta norm(G_1)^2,
  $ <eq-initial-load>
  and let $Q_n$ be the velocity stage from @eq-elimination. With
  $
    cal(S)_N=sum_(n=1)^N tau_n lr((
       norm(A_h Q_n)^2+norm(overline(partial)_tau bold(v)_h^n)^2
       +abs(overline(partial)_tau S_h^n)^2)),
  $ <eq-main-strong>
  there exist constants $c,C>0$, independent of $h$ and $tau$, such that
  $
    c (1+I_h) <= cal(S)_N <= C(1+I_h).
  $ <eq-initial-criterion>
  In particular, uniform boundedness of $I_h$ is necessary and sufficient for
  uniform boundedness of $cal(S)_N$, and a sufficient mesh condition is
  $delta(1+abs(ln h))<=K$ for a fixed constant $K$. The constants and
  small-step threshold can be chosen uniformly on each bounded set of
  initial velocities in $dot(bold(X))$.
] <thm-main>

Notice the contrast between the two statements of @thm-main: the nodal
$L^infinity$ bound @eq-main-nodes holds without a coupling condition between
$tau$ and $h$ (for sufficiently small $tau$ independent of $h$ under the stated
grading assumptions), whereas the full strong sum $cal(S)_N$ (built from the
startup nodes and the Crank–Nicolson midpoint averages) depends sharply on the
single startup quantity $I_h$, because only the first explicit convective load
acts on the unfiltered initial projection $bb(P)_h bold(v)^0$. Complementary
error and strong-stability bounds expressed directly in terms of the computed
numerical history (without a smallness threshold on $tau$) are given in
@sec-history-error.

= Consistency by averaging in time <sec-consistency>

To treat the startup and Crank–Nicolson steps uniformly, we collect the stage
variables in @tab-error-notation.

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
    caption: [Unified stage notation for the startup and Crank–Nicolson steps.],
    kind: table,
    placement: none,
  ) <tab-error-notation>
]

In this notation, $bold(e)_(bold(v))^(n,*)=q_n-Q_n$ and
$e_S^(n,*)=zeta_n-Sigma_n$. Throughout this section we abbreviate
$u(t)=bold(v)_h (t)$, $s(t)=S_h (t)$, and $F(t)=B_h (u(t),u(t))$, and denote
the step average of a function $w$ by
$ I_n w=frac(1,tau_n) integral_(t_(n-1))^(t_n) w(t) dif t. $
Substituting the exact semidiscrete samples into the numerical equations (with
both coupling terms moved to the left-hand side) defines the consistency
defects $R_(bold(v))^n$ and $R_S^n$. Because each backward difference quotient
equals the integral average of the time derivative, averaging @eq-semidiscrete
and $s'=-s/T$ over $[t_(n-1),t_n]$ yields the exact representations
$
  R_(bold(v))^n & =A_h (q_n-I_n u)+beta_n zeta_n B_h (X_n,X_n)-I_n F, \
          R_S^n & =(zeta_n-I_n s)/T-beta_n b(X_n,X_n,q_n-X_n),
$ <eq-averaged-residual>
where the second identity uses $b(X_n,X_n,X_n)=0$. At the two startup steps we
have $beta_n zeta_n=1$, whereas for $n>=3$ the endpoint average of the exact
exponential scalar differs slightly from its midpoint value:
$ beta_n zeta_n=cosh(tau_n/(2T)), quad n>=3. $ <eq-scalar-factor>

#statement([Lemma], title: [Localized residual bounds])[
  For $tau<=min(1,T)$, set
  $rho_n^2=norm(R_(bold(v))^n)_(-1,h)^2+abs(R_S^n)^2$. Then
  $
    rho_n<=C quad (n=1,2), quad
    rho_n<=C tau_n^2 sigma(t_(n-2))^(-2) quad (n>=3),
  $ <eq-residual-point>
  and for every $1<=m<=N$,
  $
    sum_(n=1)^m tau_n rho_n^2 <= C tau^4 sigma(t_m)^(4alpha-3).
  $ <eq-residual-local-sum>
] <lem-residual>
#proof[
  At startup ($n=1,2$), every term in @eq-averaged-residual is uniformly
  bounded in the relevant norm by @lem-smoothing, @eq-B111, and
  $norm(A_h w)_(-1,h)=norm(w)_1$, without invoking any time derivative at $t=0$.

  For $n>=3$, set $c=overline(t)_n$ and $J=[t_(n-2),t_n]$. Each of the three
  operations (endpoint averaging, linear extrapolation, and interval averaging
  $I_n$) reproduces $w(c)$ on affine functions of time. Applying any one of
  these operators $P$ to Taylor's integral remainder
  $integral_c^t (t-r)w''(r) dif r$, and using the uniform bound on the
  operator's weights together with $abs(t-c)<=C tau_n$ on $J$ (by the adjacent
  step-ratio bounds), yields
  $
    norm(P w-w(c))<=C tau_n^2 sup_(t in J) norm(w''(t))
  $ <eq-affine-remainder>
  in any Banach-space norm. Writing $a=sigma(t_(n-2))$, @lem-smoothing gives
  $norm(u'')_1<=C a^(-2)$ on $J$, and bilinearity together with @eq-B111 yields
  the same weight for the convective term:
  $
    norm(F'')_(-1,h)<=C(norm(u'')_1 norm(u)_1+norm(u')_1^2)<=C a^(-2).
  $
  Consequently, $q_n$, $X_n$, and $I_n u$ each lie within $C tau_n^2 a^(-2)$ of
  $u(c)$ in $H^1$, and $I_n F$ lies within the same bound of $F(c)$ in
  $norm(dot)_(-1,h)$. Expanding $B_h (X_n,X_n)-F(c)$ using the uniform $H^1$
  bound on $u$ yields the same order, while @eq-scalar-factor and the
  smoothness of $s$ give $abs(beta_n zeta_n-1)+abs(zeta_n-I_n s)<=C tau_n^2$.
  Combining these bounds in @eq-averaged-residual establishes
  @eq-residual-point.

  To sum the squared residuals without losing a logarithm at the critical
  exponent $alpha=3/4$, put $p=4alpha-3 in [0,1)$ and apply Cauchy–Schwarz to
  the integral remainder before taking the supremum over $t in J$. This bounds
  $norm(P w-w(c))^2$ by $C tau_n^3 integral_J norm(w''(r))^2 dif r$, and the
  same substitutions for $u$, $F$, and $s$ give
  $
    rho_n^2<=C tau_n^3 integral_J H(r) dif r, quad
    H(r)=1+norm(u''(r))_1^2+norm(u'(r))_1^4.
  $
  By @eq-app-eta-L2, @eq-app-y-L2, and @eq-app-y-H1 in @sec-appendix, we have
  $integral_0^T r^3 H(r) dif r<=C$ (writing
  $r^3 norm(u')_1^4=(r^2 norm(u')_1^2)(r norm(u')_1^2)$). Moreover, for $n<=m$
  and $r in J$, the grading condition @eq-grading and node comparability imply
  $tau_n^4<=C tau^4 r^3 sigma(t_m)^p$. Since each point in $(0,t_m)$ belongs to
  at most two intervals $J$ (outside the grid nodes), summing over $3<=n<=m$
  gives
  $
    sum_(n=3)^m tau_n rho_n^2
    <=C tau^4 sigma(t_m)^p integral_0^(t_m) r^3 H(r) dif r
    <=C tau^4 sigma(t_m)^p.
  $ <eq-residual-integral>
  The two startup terms contribute at most $C delta$, and for $tau<=1$ we have
  $delta asymp tau^4 delta^p<=C tau^4 sigma(t_m)^p$ since $kappa(1-p)=4$.
  This covers $m=1,2$ as well and completes the proof of @eq-residual-local-sum.
]

At $m=N$, @eq-residual-local-sum yields the global consistency bound
$ sum_(n=1)^N tau_n rho_n^2<=C tau^4. $ <eq-residual-sum>
From @eq-residual-point one also obtains the unweighted sum
$ sum_(n=3)^N rho_n<=C tau integral_(t_2)^T sigma(t)^(alpha-2) dif t
  <=C tau(1+delta^(alpha-1))<=C, $
since $delta^(1-alpha) asymp tau$.

= The joint velocity–scalar error estimate <sec-error>

== Error identity and cancellation

Using the stage notation of @tab-error-notation, define the predictor error
and nonlinear difference
$
  d_n=X_n-Y_n, quad
  D_n=B_h (X_n,X_n)-B_h (Y_n,Y_n).
$ <eq-nonlinear-difference>
Subtracting the numerical scheme from the exact consistency equations yields
$
  & overline(partial)_tau bold(e)_(bold(v))^n+A_h bold(e)_(bold(v))^(n,*) \
  & quad =R_(bold(v))^n-beta_n zeta_n D_n-beta_n e_S^(n,*) B_h (Y_n,Y_n),
$ <eq-error-velocity>
$
  & overline(partial)_tau e_S^n+frac(1, T) e_S^(n,*) \
  & quad =R_S^n+beta_n lr(⟨D_n,q_n⟩)
    +beta_n lr(⟨B_h (Y_n,Y_n),bold(e)_(bold(v))^(n,*)⟩),
$ <eq-error-scalar>
where the velocity error splitting is arranged so that the exact scalar
$zeta_n$ multiplies $D_n$.

Let $J_n^"err"=norm(bold(e)_(bold(v))^n-bold(e)_(bold(v))^(n-1))^2+abs(e_S^n-e_S^(n-1))^2$
for $n=1,2$ and $J_n^"err"=0$ for $n>=3$. Testing @eq-error-velocity by
$2tau_n bold(e)_(bold(v))^(n,*)$, multiplying @eq-error-scalar by
$2tau_n e_S^(n,*)$, and adding gives
$
  & cal(E)^n-cal(E)^(n-1)+J_n^"err" \
  & quad +2tau_n norm(bold(e)_(bold(v))^(n,*))_1^2
    +frac(2tau_n, T) abs(e_S^(n,*))^2 \
  & quad =2tau_n lr((lr(⟨R_(bold(v))^n,bold(e)_(bold(v))^(n,*)⟩)+R_S^n e_S^(n,*))) \
  & quad quad -2tau_n beta_n zeta_n lr(⟨D_n,bold(e)_(bold(v))^(n,*)⟩)
    +2tau_n beta_n e_S^(n,*) lr(⟨D_n,q_n⟩),
$ <eq-joint-identity>
in which the terms involving $e_S^(n,*) B_h (Y_n,Y_n)$ cancel identically.
Since $norm(q_n)_1<=C$, $abs(zeta_n)<=1$, and $beta_n<=exp(1)$, applying
Young's inequality and absorbing into the viscous dissipation and positive
scalar damping $1/T$ produces
$
  & cal(E)^n-cal(E)^(n-1)+J_n^"err"
    +tau_n norm(bold(e)_(bold(v))^(n,*))_1^2+frac(tau_n, T) abs(e_S^(n,*))^2 \
  & quad <=C tau_n lr((rho_n^2+norm(D_n)_(-1,h)^2)),
$ <eq-joint-inequality>
with a constant depending on $T$ but independent of the numerical velocity.
This exact cancellation of the $B_h (Y_n,Y_n)$ coupling term is the reason for
analyzing the velocity and scalar errors jointly.

== The two startup errors

At the first step, $d_1=0$ and hence $D_1=0$, so @eq-joint-inequality and
@eq-residual-point give
$ cal(E)^1+delta norm(bold(e)_(bold(v))^1)_1^2+frac(delta, T) abs(e_S^1)^2<=C delta. $
In particular, $cal(E)^1<=C delta$ and $norm(bold(e)_(bold(v))^1)_1<=C$, whence
$norm(bold(v)_h^1)_1<=C$. At the second step, writing
$ D_2=B_h (bold(e)_(bold(v))^1,bold(v)_h (t_1))+B_h (bold(v)_h^1,bold(e)_(bold(v))^1) $
and applying @eq-B111 gives $norm(D_2)_(-1,h)<=C$ without invoking any inverse
inequality. Summing @eq-joint-inequality over $n=1,2$ therefore yields
$
  cal(E)^1+cal(E)^2
  +sum_(n=1)^2 tau_n (norm(bold(e)_(bold(v))^n)_1^2+frac(1, T) abs(e_S^n)^2)
  <=C delta<=C tau^4.
$ <eq-startup-errors>
Notice that @eq-startup-errors already gives the required $O(tau^2)$ $L^2$
bound at startup (since $delta^(1/2) asymp tau^(kappa/2)<=C tau^2$); a sharper
$O(delta)$ startup bound is unnecessary.

== A localized energy estimate

For brevity we write $e_j=bold(e)_(bold(v))^j$,
$overline(e)_j=(e_j+e_(j-1))/2$, $p=4alpha-3$, and $mu=p/2$, and recall the
cumulative dissipation $cal(D)_m$ from @uc-dissipation. The following discrete
Gronwall bound serves both divergence regimes: whenever
$
  norm(D_n)_(-1,h)^2<=a_n (cal(E)^(n-1)+cal(E)^(n-2))+b_n,
  quad 3<=n<=m,
$ <eq-D-majorant>
holds with $a_n,b_n>=0$, we have for every $2<=j<=m$,
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j
  <=C exp(C sum_(n=3)^j tau_n a_n)
    lr((tau^4 sigma(t_j)^p+sum_(n=3)^j tau_n b_n)).
$ <eq-prefix-energy>
To see this, set $Z_j=max_(0<=i<=j) (cal(E)^i+cal(D)_i)$ with $cal(D)_0=0$.
Adding the accumulated past dissipation to @eq-joint-inequality yields
$
  Z_j<=(1+C tau_j a_j) Z_(j-1)+C tau_j (rho_j^2+b_j),
  quad 3<=j<=m,
$
whose coefficients multiply only past errors; iterating from $Z_2<=C delta$
(via @eq-startup-errors), applying $1+x<=exp(x)$ and @eq-residual-local-sum,
and bounding the left-hand side of @eq-prefix-energy by $2 Z_j$ gives the
claimed inequality.

For $n>=3$, bilinearity expands the nonlinear difference as
$
  D_n=B_h (d_n,X_n)+B_h (X_n,d_n)-B_h (d_n,d_n).
$ <eq-D-split>
By @lem-smoothing, @eq-discrete-GN, and the bounded adjacent step ratios,
$
  norm(X_n)_1<=C, quad M(X_n)<=C sigma(t_(n-2))^(-1/4), \
  norm(d_n)^2<=C (cal(E)^(n-1)+cal(E)^(n-2)),
$ <eq-X-d>
where $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$. The first two terms on
the right-hand side of @eq-D-split are directly controlled by @eq-B-linear.
Suppose for induction that the quadratic term satisfies
$
  norm(B_h (d_n,d_n))_(-1,h)<=tau^2, quad 3<=n<=m
$ <eq-quadratic-induction>
(which is vacuous for $m=2$). Then @eq-D-majorant holds with
$a_n=C sigma(t_(n-2))^(-1/2)$ and $b_n=2 tau^4$. Since
$
  sum_(n=3)^N tau_n sigma(t_(n-2))^(-1/2)
  <=C integral_0^T sigma(t)^(-1/2) dif t<=C
$ <eq-integrable-coefficient>
and $t_j<=C_T sigma(t_j)^p$, @eq-prefix-energy (together with
@eq-startup-errors at $j=1$) yields
$
  max_(0<=i<=j) cal(E)^i+cal(D)_j<=C tau^4 sigma(t_j)^p,
  quad 1<=j<=m,
$ <eq-localized-induction>
with a constant independent of $m$, $h$, and $tau$.

== From midpoint dissipation to nodal errors <sec-nodal-closure>

#proof[
  We now prove @thm-original. Let $tau<=min(1,T)$; since $tau$ is the largest
  step size, both startup nodes satisfy $t_1,t_2 in [0,2tau]$. We first extract
  an $H^1$ tail estimate from the prefix bound @eq-localized-induction, and
  then close the induction separately for the two divergence regimes.

  *Step 1 (Dyadic summation of midpoint errors).* For any $s>=t_2$, consider
  the dyadic block $I_s={n:3<=n<=m, s<t_n<=2s}$. Whenever $I_s$ is nonempty,
  grading gives $tau_n>=c tau s^alpha$ and $sum_(n in I_s) tau_n<=2s$.
  Evaluating @eq-localized-induction at the last index of $I_s$ yields
  $
    sum_(n in I_s) tau_n norm(overline(e)_n)_1^2<=C tau^4 s^p, quad
    sum_(n in I_s) tau_n^(-1)<=C tau^(-2)s^(1-2alpha),
  $
  and Cauchy–Schwarz therefore implies
  $
    sum_(n in I_s) norm(overline(e)_n)_1<=C tau s^((p+1-2alpha)/2)
      =C tau s^(alpha-1).
  $
  Summing over the geometric sequence of blocks $I_s,I_(2s),I_(4s),dots$
  converges because $alpha<1$, giving
  $
    sum_(3<=n<=m, t_n>s) norm(overline(e)_n)_1<=C tau s^(alpha-1).
  $ <eq-midpoint-tail>
  At $s=t_2$, the right-hand side is uniformly bounded because
  $delta^(1-alpha) asymp tau$. Starting from $norm(e_2)_1<=C$ in
  @eq-startup-errors and iterating the nodal recurrence
  $e_j=2 overline(e)_j-e_(j-1)$, we obtain $max_(0<=j<=m)norm(e_j)_1<=C$.

  *Step 2 (Pointwise divergence-free spaces, including $alpha=3/4$).* Assume
  inductively that $norm(e_i)_1<=K$ for all $i<m$, with $K>=1$ to be chosen
  below. Because $dot(bold(X))_h subset dot(bold(X))$, the divergence term in
  @eq-trilinear vanishes and Ladyzhenskaya's inequality yields
  $norm(B_h (d_n,d_n))_(-1,h)<=norm(d_n)_(L^4)^2<=C norm(d_n) norm(d_n)_1$.
  Thus @eq-D-majorant holds through $m$ with $b_n=0$ and
  $a_n=C(sigma(t_(n-2))^(-1/2)+K^2)$, so @eq-prefix-energy produces
  @eq-localized-induction with prefactor $C exp(C K^2 t_j)$, where $C$ is
  independent of $K$, $h$, and $tau$. Set $s_0=min(T,K^(-2))$. Up to time
  $s_0$, the exponential prefactor is bounded independently of $K$, so Step 1
  (combined with startup) yields a $K$-independent bound
  $norm(e_j)_1<=C_*$ for all $t_j<=s_0$. We fix $K>2C_*+1$ and restrict $tau$
  small enough that $t_2<=s_0$. Beyond $s_0$, Step 1 applied to the full prefix
  through $m$ gives
  $2 sum_(3<=n<=m,t_n>s_0) norm(overline(e)_n)_1<=C_K tau s_0^(alpha-1)$,
  which is strictly less than $K/2$ for sufficiently small $tau$. By the
  alternating nodal recurrence, $norm(e_m)_1<=K$, closing the induction from
  @eq-startup-errors and establishing @eq-localized-induction through $N$ even
  at the critical exponent $p=0$ ($alpha=3/4$).

  *Step 3 (Weakly divergence-free spaces).* Suppose now that $3/4<alpha<1$ and
  that @eq-quadratic-induction holds up to $m$, so @eq-localized-induction is
  available through $m$. For each $j<=m$, let $ell<=j$ be the largest index
  satisfying $t_ell<=2tau$, and split the alternating nodal recurrence at $ell$:
  $
    e_j=u_j+w_j, quad u_j=(-1)^(j-ell)e_ell, quad
    w_j=2 sum_(i=ell+1)^j (-1)^(j-i)overline(e)_i.
  $ <eq-node-split>
  If $t_j<=2tau$, then $w_j=0$; otherwise $ell>=2$, so every term in the sum
  for $w_j$ is a Crank–Nicolson midpoint average. Applying
  @eq-localized-induction at $ell$ and @eq-midpoint-tail with $s=2tau$ gives
  $
    norm(u_j)<=C tau^(2+mu), & quad norm(u_j)_1<=C, \
    norm(w_j)<=C tau^2, & quad norm(w_j)_1<=C tau^alpha,
  $ <eq-two-errors>
  where the $L^2$ bound on $w_j$ follows from $w_j=e_j-u_j$. Thus the
  potentially oscillatory initial-layer mode $u_j$ enjoys an extra $tau^mu$
  factor in $L^2$, whereas the post-layer component $w_j$ is small in $H^1$.

  *Step 4 (Closing the quadratic convective term).* If $m<N$, applying the
  linear extrapolation operator at step $m+1$ to @eq-node-split yields
  $d_(m+1)=a+b$, where $a$ and $b$ inherit the respective bounds of
  @eq-two-errors by the bounded extrapolation weights. We apply @eq-B-product
  with $a$ in the $L^r$ norm to the three terms containing $a$, namely
  $B_h (a,a)$, $B_h (a,b)$, and $B_h (b,a)$, and apply @eq-B-product to
  $B_h (b,b)$ as well. Setting $epsilon=mu/4$ gives
  $
    norm(B_h (a+b,a+b))_(-1,h)
    & <=C_epsilon norm(a)^(1-epsilon)norm(a)_1^epsilon
       (norm(a)_1+norm(b)_1) \
    & quad +C_epsilon norm(b)^(1-epsilon)norm(b)_1^(1+epsilon) \
    & <=C_epsilon lr((tau^((2+mu)(1-epsilon))
         +tau^(2(1-epsilon)+alpha(1+epsilon)))).
  $ <eq-quadratic-improvement>
  Both exponents exceed $2$: their excesses over $2$ are $mu(2-mu)/4$ and
  $alpha-(2-alpha)mu/4$, both strictly positive because $0<mu<1/2$ and
  $alpha>3/4$. We therefore choose $tau_0>0$ so that the right-hand side of
  @eq-quadratic-improvement is at most $tau^2$ for all $0<tau<=tau_0$. Because
  the constants in @eq-localized-induction were derived with the fixed unit
  coefficient in @eq-quadratic-induction, this choice of $tau_0$ is independent
  of $h$ and $m$, closing
  the induction from $m=2$ through $N$ without any pointwise divergence
  constraint.

  *Step 5 (Conclusion of the proof).* We have established @uc-local-error and
  the uniform bound $max_j norm(e_j)_1<=C$. Adding the semidiscrete $H^1$
  bound of @lem-smoothing and using the bounded step ratios yields
  @uc-nodal-stability, while the triangle inequality combined with @lem-spatial
  proves @uc-total-error. Finally, since $Y_n$ and $Q_n$ are uniformly bounded
  in $H^1$ and $abs(Sigma_n)<=C$ by @prop-energy, the discrete equations and
  @eq-B111 immediately imply
  $
    norm(overline(partial)_tau bold(v)_h^n)_(-1,h)
    & <=norm(Q_n)_1+C norm(Y_n)_1^2<=C, \
    abs(overline(partial)_tau S_h^n)
    & <=abs(Sigma_n)/T+C norm(Y_n)_1^2 norm(Q_n)_1<=C,
  $
  which proves @uc-time-stability (and, upon summing the squares weighted by
  $tau_n$, the corresponding time-integrated bounds).
]

== Error bounds in terms of the numerical history <sec-history-error>

For a given computation without imposing the small-step threshold $tau<=tau_0$
of @thm-original, one can also bound the error directly in terms of the
computed velocity history. With $M(a)=norm(a)_(L^infinity)+norm(nabla a)_(L^4)$
as in @eq-X-d, define
$
  Lambda_h=sum_(n=3)^N tau_n norm(Y_n)_1^2, quad
  Gamma_h=sum_(n=3)^N tau_n M(Y_n)^2.
$ <hist-history>
Here $Lambda_h$ is guaranteed to be uniformly bounded by @uc-nodal-stability
for sufficiently small $tau$, while $Gamma_h$ tracks stronger spatial norms.

#statement([Theorem], title: [Error estimate controlled by the numerical history])[
  Assume the spatial hypotheses of @sec-space, $bold(v)^0 in dot(bold(X))$,
  the initialization of @sec-scheme, and the mesh assumptions
  @eq-alpha–@eq-grading with the stated step-ratio bounds. For
  $0<tau<=min(1,T)$, define
  $
    cal(R)_h=cases(
      Lambda_h & "when " dot(bold(X))_h subset dot(bold(X)),
      Gamma_h & "for any of the stated conforming mixed spaces".
    )
  $ <hist-R>
  With the error dissipation $cal(D)_N$ from @uc-dissipation, there exist
  constants $C_0,C_1>0$, independent of $h$, $tau$, $N$, and the numerical
  history, such that
  $
    max_(0<=n<=N) cal(E)^n+cal(D)_N
    <=C_0 exp(C_1 cal(R)_h)tau^4.
  $ <hist-error-bound>
  Consequently, for every $1<=n<=N$,
  $
    & norm(bold(v)(t_n)-bold(v)_h^n)
      <=C_0 h^2 sigma(t_n)^(-1/2)+C_0 exp(C_1 cal(R)_h)tau^2, \
    & abs(exp(-t_n/T)-S_h^n)
      <=C_0 exp(C_1 cal(R)_h)tau^2.
  $ <hist-total-error>
  No coupling between $tau$ and $h$ is imposed, nor is any smallness condition
  required on individual history terms or on $cal(R)_h$. In particular, any
  uniform bound $cal(R)_h<=K$ immediately yields a uniform second-order temporal
  error bound with a constant depending on $K$.
] <thm-history-error>

#proof[
  When $cal(R)_h=Gamma_h$, rewrite $D_n=B_h (d_n,X_n)+B_h (Y_n,d_n)$ and apply
  the separate pairing estimates from @eq-B-linear to obtain
  $
    norm(D_n)_(-1,h)<=C(M(X_n)+M(Y_n))norm(d_n).
  $
  When $cal(R)_h=Lambda_h$ and $dot(bold(X))_h subset dot(bold(X))$, expand
  $D_n$ via @eq-D-split and bound the quadratic term using exact
  incompressibility and Ladyzhenskaya's inequality:
  $
    norm(B_h (d_n,d_n))_(-1,h)<=norm(d_n)_(L^4)^2
    <=C norm(d_n) norm(d_n)_1<=C norm(d_n)(1+norm(Y_n)_1).
  $
  In both cases, @eq-X-d implies @eq-D-majorant with $b_n=0$ and
  $
    a_n=C(sigma(t_(n-2))^(-1/2)+omega_n), quad
    omega_n=cases(
      norm(Y_n)_1^2 & "for " Lambda_h,
      M(Y_n)^2 & "for " Gamma_h.
    )
  $
  By @eq-integrable-coefficient, $sum_(n=3)^N tau_n a_n<=C(1+cal(R)_h)$, so
  applying @eq-prefix-energy at $j=N$ establishes @hist-error-bound. Taking
  square roots and invoking @lem-spatial yields @hist-total-error.
]

Note that the unconditional energy identity @eq-energy-CN controls the midpoint
averages $overline(bold(v))_h^n$, whereas the history quantity @hist-history
involves the extrapolated predictors $tilde(bold(v))_h^n$; the two differ by
$tau_n/2$ times the difference of consecutive discrete time difference
quotients,
$
  tilde(bold(v))_h^n-overline(bold(v))_h^n
  =tau_n/2 lr((overline(partial)_tau bold(v)_h^(n-1)-overline(partial)_tau bold(v)_h^n)), quad n>=3.
$ <hist-average-extrapolation>
In @sec-nodal-closure, uniform nodal $H^1$ control
was recovered by summing localized midpoint errors. Incorporating the two
startup steps into the history monitor likewise gives a sufficient condition
for controlling the strong norms of the numerical solution.

#block(breakable: false)[
  #statement([Proposition], title: [Strong stability under a full numerical-history bound])[
    With $Y_1=bold(v)_h^0$, $Y_2=bold(v)_h^1$, and $Y_n=tilde(bold(v))_h^n$ for
    $n>=3$, define
    $ hat(Gamma)_h=sum_(n=1)^N tau_n M(Y_n)^2. $ <hist-full-Gamma>
    Under the same spatial and temporal assumptions, there exist constants
    $C_0,C_1>0$, independent of $h$, $tau$, $N$, and the numerical history,
    such that
    $
      & max_(0<=n<=N) (norm(bold(v)_h^n)_1^2+abs(S_h^n)^2) \
      & quad +sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
        +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2 \
      & quad +sum_(n=1)^N tau_n
        (norm(overline(partial)_tau bold(v)_h^n)^2+abs(overline(partial)_tau S_h^n)^2)
        <=C_0 exp(C_1 hat(Gamma)_h).
    $ <hist-strong-bound>
    In particular, a uniform bound on $hat(Gamma)_h$ implies the displayed
    strong stability estimates without any $tau$–$h$ coupling.
  ] <prop-history-strong>
]

#proof[
  Let $Q_n,Sigma_n$ be the stage values in @tab-error-notation and set
  $G_n=B_h (Y_n,Y_n)$. By the Riesz definition of $B_h$, the skew form
  @eq-trilinear, and the $L^2$ contractivity of $bb(P)_h$,
  $
    norm(G_n)
    <=C norm(Y_n)_(L^infinity)norm(Y_n)_1
    <=C M(Y_n)norm(Y_n)_1.
  $ <hist-strong-load>
  Write $H_n=norm(bold(v)_h^n)_1^2$ and $omega_n=M(Y_n)^2$, and let $J_(1,n)$ be
  $norm(bold(v)_h^n-bold(v)_h^(n-1))_1^2$ for $n=1,2$ and $0$ for $n>=3$.
  Since @prop-energy uniformly bounds $abs(Sigma_n)$ and $norm(Q_n)$, testing
  the discrete velocity equation by $2tau_n A_h Q_n$ and applying Young's
  inequality gives
  $
    H_n-H_(n-1)+J_(1,n)+tau_n norm(A_h Q_n)^2
    <=C tau_n norm(G_n)^2
    <=C tau_n omega_n norm(Y_n)_1^2.
  $ <hist-H1-recurrence>
  At startup, $norm(Y_n)_1^2=H_(n-1)$, while at Crank–Nicolson steps the
  bounded extrapolation coefficients give
  $ norm(Y_n)_1^2<=C_r (H_(n-1)+H_(n-2)). $ <hist-extrapolated-H1>
  Consequently, $Z_m=max_(0<=j<=m)H_j$ satisfies
  $ Z_m<=(1+C tau_m omega_m)Z_(m-1), quad 1<=m<=N, $ <hist-Z-recurrence>
  where $C$ absorbs the step-ratio bound. Because all factors multiply known
  history values, iterating without any step-size smallness assumption and
  invoking @eq-Ph-stable yields
  $
    max_(0<=n<=N)norm(bold(v)_h^n)_1^2
    <=H_0 exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h).
  $ <hist-H1-bound>
  Combining @hist-strong-load and @hist-H1-bound gives
  $
    sum_(n=1)^N tau_n norm(G_n)^2
    <=C hat(Gamma)_h exp(C hat(Gamma)_h).
  $ <hist-full-load-sum>
  Summing the first inequality of @hist-H1-recurrence over $1<=n<=N$ and
  dropping the nonnegative terminal and jump terms then yields
  $
    sum_(n=1)^N tau_n norm(A_h Q_n)^2
    <=C lr((H_0+sum_(n=1)^N tau_n norm(G_n)^2))
    <=C(1+hat(Gamma)_h)exp(C hat(Gamma)_h)
    <=C exp(C hat(Gamma)_h),
  $ <hist-Stokes-sum>
  after enlarging the constant in the exponential.

  Finally, from the discrete velocity and scalar equations we read off
  $
    norm(overline(partial)_tau bold(v)_h^n)^2
    <=C(norm(A_h Q_n)^2+norm(G_n)^2),
  $ <hist-velocity-time>
  $
    abs(overline(partial)_tau S_h^n)^2
    <=C(abs(Sigma_n)^2+norm(G_n)^2 norm(Q_n)^2)
    <=C(1+norm(G_n)^2).
  $ <hist-time-differences>
  Multiplying by $tau_n$, summing over $n$, and combining @hist-full-load-sum,
  @hist-Stokes-sum, $sum_n tau_n=T$, and the scalar bound of @prop-energy
  completes the proof of @hist-strong-bound.
]

Because $Gamma_h$ begins at $n=3$ whereas @hist-strong-bound involves all
steps, bounding the full discrete Stokes sum requires isolating the two startup
convective loads. Note also that @prop-history-strong provides a sufficient
condition for strong stability rather than asserting an a priori uniform bound
on $hat(Gamma)_h$ itself, whose first term $delta M(bb(P)_h bold(v)^0)^2$
probes the unfiltered initial projection in $W^(1,4)$.

= Strong stability of the numerical solution <sec-strong>

== Spectral bands and the initial convective load

#proof[
  We now prove @thm-main. Write $V_n=bold(v)_h^n$, $U_n=bold(v)_h (t_n)$,
  $e_n=U_n-V_n$, and $G_n=B_h (Y_n,Y_n)$. By @thm-original and the step-ratio
  bounds, $norm(Y_n)_1<=C$ for every $n$, and @prop-energy gives
  $abs(beta_n Sigma_n)<=C$.

  *Step 1 (Dyadic spectral bands).* For $lambda=2^k/delta$ ($k in ZZ$), let
  $P_lambda$ denote the orthogonal spectral projector of $A_h$ onto the band
  $[lambda,2lambda)$. Applying the discrete $L^infinity$ estimate in
  @eq-discrete-GN on the range of $P_lambda$ yields
  $
    norm(P_lambda z)_(L^infinity)
    <=C sqrt(lambda) norm(P_lambda z)<=C norm(P_lambda z)_1.
  $ <eq-band-agmon>
  We derive geometrically decaying bounds on either side of the startup
  frequency $1/delta$.

  *Step 2 (Low frequencies, $lambda delta<=1$).* Set $s=2/lambda>=t_2$, and
  define the nodal splitting @eq-node-split with $ell<=j$ chosen as the last
  index satisfying $t_ell<=s$ (replacing the fixed cutoff $2tau$ by the
  frequency-dependent time $s$). By @uc-local-error (with $mu=2alpha-3/2$), the
  first component has $L^2$ norm at most $C tau^2 s^mu$; by @eq-midpoint-tail,
  the second component has $H^1$ seminorm at most $C tau s^(alpha-1)$ (and
  vanishes if $s>=t_j$). Applying the two inequalities of @eq-band-agmon
  separately and using $tau asymp delta^(1-alpha)$ gives
  $
    norm(P_lambda e_j)_(L^infinity)
    & <=C (sqrt(lambda) tau^2 s^mu + tau s^(alpha-1)) \
    & <=C ((lambda delta)^(2(1-alpha))+(lambda delta)^(1-alpha)),
  $ <eq-band-low>
  which is summable over $lambda delta<=1$ since both exponents are positive.

  *Step 3 (High frequencies, $lambda delta>1$).* For $j>=1$, @lem-smoothing and
  @eq-band-agmon give
  $
    norm(P_lambda U_j)_(L^infinity)
    <= C lambda^(-1/2) norm(A_h U_j)<=C (lambda delta)^(-1/2).
  $
  To bound $P_lambda V_j$, take any unit $L^2$ vector $z$ in the range of
  $P_lambda$. Ladyzhenskaya's inequality gives $norm(z)_(L^4)<=C lambda^(1/4)$,
  so by the skew form @eq-trilinear,
  $
    abs((G_n,z))<=C norm(Y_n)_(L^4) norm(Y_n)_1 norm(z)_(L^4)
    <=C lambda^(1/4),
  $
  and hence $norm(P_lambda G_n)<=C lambda^(1/4)$ for all $n>=1$ (including
  startup). Setting $theta_n=1$ for $n<=2$, $theta_n=1/2$ for $n>=3$, and
  $L_n=I+theta_n tau_n A_h$, we rewrite the scheme as the endpoint recurrence
  $
    V_n=L_n^(-1)(I-(1-theta_n) tau_n A_h)V_(n-1)
       -tau_n beta_n Sigma_n L_n^(-1) G_n.
  $
  On the spectral band $[lambda,2lambda)$, the homogeneous amplification factor
  has modulus at most $1$ for every $n$ and is bounded by $(1+delta lambda)^(-1)$
  at $n=1$, while $tau_n norm(L_n^(-1) P_lambda)<=2/lambda$. Iterating from
  $norm(V_0)_1<=C$ and applying @eq-band-agmon yields
  $
    norm(P_lambda V_j)_(L^infinity)
    <= C ((delta lambda)^(-1)+N lambda^(-1/4)).
  $ <eq-band-high>
  By grading, $N-2<=C tau^(-1) sum_(n=3)^N tau_n t_n^(-alpha)
  <=C tau^(-1) integral_0^T t^(-alpha) dif t<=C tau^(-1)$, so
  $N delta^(1/4)<=C$ because $kappa>=4$. Thus the high-frequency bands also
  decay geometrically and sum uniformly. Combining Steps 2 and 3 proves
  $max_(1<=j<=N) norm(e_j)_(L^infinity)<=C$, and the weighted bound on
  $norm(V_j)_(L^infinity)$ in @eq-main-nodes then follows from @lem-smoothing
  and @eq-discrete-GN applied to $U_j$.

  *Step 4 (Characterization via the initial convective load).* Combining
  @hist-strong-load with @eq-main-nodes yields $delta norm(G_2)^2<=C delta^(1/2)$
  at the second step and $norm(G_n)^2<=C sigma(t_(n-2))^(-1/2)$ for $n>=3$.
  By @eq-integrable-coefficient,
  $
    sum_(n=1)^N tau_n norm(G_n)^2<=I_h+C.
  $
  Summing the first inequality of @hist-H1-recurrence and invoking
  @hist-velocity-time–@hist-time-differences therefore establishes the upper
  bound in @eq-initial-criterion. Conversely, @uc-time-stability gives
  $abs(S_h^1-1)<=C delta$, so $beta_1 S_h^1>=1/2$ for sufficiently small
  $tau$, and the first momentum equation implies
  $
    I_h<=C delta (norm(overline(partial)_tau V_1)^2+norm(A_h V_1)^2)
    <=C cal(S)_N.
  $
  The scalar supplies a lower bound even for zero initial velocity.
  Since $S_h^0=1$ and $abs(S_h^N-exp(-1))<=C tau^2$ by @uc-total-error,
  reducing the mesh-independent threshold if necessary gives
  #unnum[$
    cal(S)_N >= sum_(n=1)^N tau_n abs(overline(partial)_tau S_h^n)^2
      >= frac(abs(S_h^N-1)^2,T) >= frac((1-exp(-1))^2,4T).
  $]
  Combining these two lower bounds proves @eq-initial-criterion. All
  estimates above use only an upper bound for $norm(bold(v)^0)_1$.
  Finally, by Poincaré's inequality and @eq-inverse, the spectrum of $A_h$
  lies in $[c,C h^(-2)]$ and therefore intersects at most $C(1+abs(ln h))$
  dyadic bands. Applying Cauchy–Schwarz to @eq-band-agmon over these bands and
  using $H^1$ orthogonality yields the discrete Brezis–Gallouët inequality
  $norm(V_0)_(L^infinity)^2<=C(1+abs(ln h))norm(V_0)_1^2$.
  Together with @eq-Ph-stable and @hist-strong-load this proves sufficiency
  of $delta(1+abs(ln h))<=K$.
]

== Sharp logarithmic growth for a fixed datum <sec-failure>

Fix a closed disk of radius $R>0$ in the interior of $Omega$, and use polar
coordinates $(r,theta)$ about its center. Write $nabla^perp=(partial_y,-partial_x)$.
For $0<r<R$ use the logarithmic radius $s=1+ln(R/r)$ and set
$
  F(s)=s^(1/3) exp lr((-1/(exp(2(s-1))-1))), quad
  psi=r sin(theta) F(s), quad u_0=nabla^perp psi,
$ <eq-rough-datum>
and extend $psi$ by zero at the center and outside the disk. In this and
the next subsection write $L=ln(1/h)$ for $h$ sufficiently small and
$cal(G)_h (u)=B_h (bb(P)_h u,bb(P)_h u)$. Both subsections use exact mass
projection and the spatial estimates of @sec-space.

#block(breakable: false)[
#statement([Theorem], title: [Sharp order for the fixed singular velocity])[
  The velocity in @eq-rough-datum belongs to $dot(bold(X))$. Under the
  spatial assumptions of @sec-space, in either divergence regime,
  $
    norm(cal(G)_h (u_0))^2 asymp L^(1/3).
  $ <eq-rough-order>
  Under the time-mesh and small-step assumptions of @thm-main with
  $bold(v)^0=u_0$ and zero forcing, $cal(S)_N asymp 1+delta L^(1/3)$.
  Thus $delta L^(1/3)=O(1)$ is necessary and sufficient for boundedness
  of the strong sum for this datum. On every such fixed time grid the
  sum diverges as $h arrow 0$, while @uc-nodal-stability and @eq-main-nodes
  remain uniform in $h$.
] <thm-rough>
]

#proof[
  *The initial velocity.* The cutoff in $F$ equals
  $exp(-r^2/(R^2-r^2))$ and vanishes to all orders at $r=R$.
  As $s arrow infinity$, the cutoff tends to one and its first three
  $s$-derivatives are $O(exp(-2s))$. Indeed the
  cutoff is smooth in $z=exp(-2(s-1))$ near zero and
  $dif/(dif s)=-2z dif/(dif z)$. Hence
  #unnum[$
    s^(-1/3) F arrow 1, quad s^(2/3) F' arrow 1/3, quad
    s^(5/3) F'' arrow -2/9, quad s^(8/3) F''' arrow 10/27.
  $]
  In the polar frame $u_r=F cos theta$ and $u_theta=-(F-F') sin theta$.
  Thus $u_0=(F,0)+F'(-sin^2 theta,sin theta cos theta)$ in Cartesian
  coordinates. In particular $u_0$ is unbounded but square-integrable.
  Differentiating this expression gives
  $abs(nabla u_0)<=C r^(-1)(abs(F')+abs(F''))$. Its square is integrable
  near the center since $integral_2^infinity s^(-4/3) dif s<infinity$.
  The boundary terms in integration by parts on $r>epsilon$ vanish as
  $epsilon arrow 0$, being at most $C epsilon (1+ln(R/epsilon))^(1/3)$ for smooth tests.
  Thus these are also the weak derivatives across the center, and
  $u_0 in dot(bold(X))$ by the stream function representation.

  *Solenoidal tests.* Let $rho(x)=x^3 (1-x)^3$ on $[0,1]$ and zero elsewhere.
  For $j=0,1,dots$ put $x=s-j-2$ and
  $w_j=nabla^perp [rho(x)sin(2theta)]$, extended by zero off its annulus.
  The first two derivatives of $rho$ vanish at both endpoints, so
  $w_j in dot(bold(X)) inter H^2 (Omega)^2$. The scaled polar components
  $r w_j=(2rho cos(2theta),rho' sin(2theta))$ give, since $frac(dif r,r)=-dif s$,
  #unnum[$
    norm(w_j)^2=D^2:=pi integral_0^1 (4rho^2+(rho')^2) dif x>0, quad
    norm(w_j)_(H^2)+norm(w_j)_(W^(1,infinity))<=C exp(2j).
  $]
  Indeed each test is a dilation of $w_0$ by the length factor $exp(-j)$
  with amplitude $exp(j)$. The annuli are disjoint up to their boundaries,
  so the $w_j/D$ form an orthonormal family in $L^2 (Omega)^2$.

  *The convective moment.* For $a=(u_0 dot nabla)u_0$, differentiating the
  polar components, including the derivatives of the frame, gives
  #unnum[$
    r a_r &= -F F' cos(2theta)-(F')^2 sin^2 theta, quad
    r a_theta = ((F')^2-F F'') sin(2theta)/2.
  $]
  Since $nabla dot u_0=0$, angular integration now yields
  $
    b(u_0,u_0,w_j)=pi integral_0^1
      lr([rho(-2F F'+(F')^2)+rho'/2 ((F')^2-F F'')]) dif x,
  $ <eq-rough-moment>
  with $F$ and its derivatives evaluated at $s=j+2+x$. Uniformly on
  $0<=x<=1$, $j^(1/3) F F' arrow 1/3$ and
  $j^(1/3)((F')^2+abs(F F'')) arrow 0$. Thus
  #unnum[$
    j^(1/3)b(u_0,u_0,w_j) arrow -frac(2pi,3) integral_0^1 rho(x) dif x<0.
  $]

  *Passage to the discrete load.* Write $p=bb(P)_h u_0$, $d=p-u_0$.
  By @eq-Ph-stable and best approximation with @eq-fortin-approx at $s=1$,
  $norm(p)_1<=C$ and $norm(d)<=C h$. For any
  $w in dot(bold(X)) inter H^2 (Omega)^2$, compare $bb(P)_h w$ with
  $Z_h w=R_h (w,0)$. Mass contraction, @eq-inverse and @eq-stokes-approx give
  #unnum[$
    norm(bb(P)_h w-w)_1
    <= C h^(-1) norm(w-Z_h w)+norm(Z_h w-w)_1
    <= C h norm(w)_(H^2).
  $]
  Taking $w=w_j$, orthogonality of the mass projection and @eq-operators give
  #unnum[$
    (G_1,w)-b(u_0,u_0,w)
    = b(p,p,bb(P)_h w-w)+b(d,p,w)+b(u_0,d,w).
  $]
  The first term is bounded by $C norm(p)_1^2 norm(bb(P)_h w-w)_1$.
  For $z in bold(X)$, the skew form @eq-trilinear and integration by parts give
  #unnum[$
    abs(b(d,z,w))+abs(b(z,d,w))<=C norm(d) norm(z)_1 norm(w)_(W^(1,infinity)).
  $]
  In particular, $b(z,d,w)=-((z dot nabla)w,d)-1/2 ((nabla dot z)w,d)$,
  so no derivative of $d$ is needed. Together these bounds yield
  $
    abs((G_1,w_j)-b(u_0,u_0,w_j))<=C h exp(2j).
  $ <eq-rough-transfer>

  *Lower bound.* Take $m=floor(L/8)$ and $m<=j<2m$.
  Then $h exp(2j)<=exp(-4m)=o(m^(-1/3))$. The nonzero limit following
  @eq-rough-moment and @eq-rough-transfer give $abs((G_1,w_j))>=c m^(-1/3)$
  throughout this block for all sufficiently small $h$. Bessel's inequality
  applied to the continuous tests gives
  #unnum[$
    norm(G_1)^2>=D^(-2) sum_(j=m)^(2m-1) abs((G_1,w_j))^2
    >=c m^(1/3)>=c' L^(1/3).
  $]

  *A solenoidal comparison at scale $h$.* Fix a smooth cutoff
  $0<=chi<=1$ equal to one on $(-infinity,0]$ and zero on $[1,infinity)$.
  For $L>=4$ put
  #unnum[$
    f(s)=F(L)+chi(s-L)(F(s)-F(L)), quad
    v=nabla^perp [r sin(theta) f(s)].
  $]
  The field $v$ agrees with $u_0$ for $s<=L$ inside the disk and is
  constant near the center. With the same zero extension at $r=R$,
  $v in dot(bold(X)) inter H^2 (Omega)^2$. Only the comparison uses the
  cutoff. The method still starts from $p=bb(P)_h u_0$.

  Set $J(f)=abs(f')+abs(f'')+abs(f''')$. For $s>=L$, the mean value
  theorem gives $abs(F(s)-F(L))<=C(s-L)L^(-2/3)$. Differentiating the
  cutoff product and using the bounds on $F$ gives
  #unnum[$
    abs(F-f)+abs(F'-f') &<=C(1+s-L)L^(-2/3) && (s>=L), \
    abs(f) &<=C s^(1/3), quad J(f)<=C s^(-2/3) quad && (2<=s<=L+1).
  $]
  Indeed derivatives of $chi$ occur only in the unit transition interval,
  where $s asymp L$ and the increment of $F$ is $O(L^(-2/3))$.
  Beyond it $J(f)=0$. The Cartesian formula above gives
  $abs(v)<=abs(f)+abs(f')$, $abs(nabla v)<=C r^(-1) J(f)$ and
  $abs(nabla^2 v)<=C r^(-2) J(f)$.

  Write $d_L=L^(-2/3)$. The radius at $s=L$ is $exp(1)R h$.
  Changing variables to $x=s-L$ in the inner disk gives
  #unnum[$
    norm(u_0-v)^2 <= C h^2 d_L^2 integral_0^infinity exp(-2x)(1+x)^2 dif x
      <= C h^2 d_L^2.
  $]
  On the fixed outer annulus $1<s<2$ all derivatives are bounded.
  Using $norm(v)_(H^2)<=C norm(nabla^2 v)$ for zero boundary values,
  polar integration gives
  #unnum[$
    h^2 norm(v)_(H^2)^2 &<= C lr((h^2+
      integral_2^(L+1) exp(2(s-L)) s^(-4/3) dif s)) <= C d_L^2, \
    norm(abs(v) thin abs(nabla v))^2 &<= C lr((1+
      integral_2^(L+1) s^(-2/3) dif s)) <= C L^(1/3), quad
    norm(v)_(L^infinity)<=C L^(1/3).
  $]
  For the first integral, the part below $L/2$ is $O(exp(-L))$
  since $s^(-4/3)$ is integrable at infinity. Above $L/2$ the power is
  at most $C L^(-4/3)$ and the exponential has bounded integral.

  *Upper bound for the projected load.* Let $e=p-v$. Since
  $Z_h v in dot(bold(X))_h$, mass contraction gives
  $norm(p-Z_h v)<=norm(u_0-v)+norm(v-Z_h v)<=C h d_L$.
  By @eq-inverse on $p-Z_h v$ and @eq-stokes-approx on $v$,
  #unnum[$
    norm(e)+h norm(e)_1<=C h d_L, quad norm(e)_(L^4)<=C h^(1/2) d_L,
    quad norm(nabla p)_(L^4)<=C h^(-1/2).
  $]
  Here the second bound is Ladyzhenskaya's inequality, and the last uses
  the elementwise inverse estimate and $norm(p)_1<=C$. The pointwise
  convective load, including the divergence correction in @eq-trilinear,
  is bounded by $C abs(p) thin abs(nabla p)$. Since
  $abs(p) thin abs(nabla p)<=abs(e) thin abs(nabla p)+abs(v) thin abs(nabla e)+abs(v) thin abs(nabla v)$,
  contraction of its mass projection gives
  #unnum[$
    norm(G_1) &<= C lr((norm(e)_(L^4) norm(nabla p)_(L^4)
        +norm(v)_(L^infinity) norm(e)_1 + norm(abs(v) thin abs(nabla v)))) \
      &<= C (d_L + L^(1/3)d_L + L^(1/6)) <= C L^(1/6).
  $]
  Squaring proves the upper bound in @eq-rough-order. The assertion for
  $cal(S)_N$ follows from @eq-initial-criterion.
]

The same example separates convergence from strong stability under joint
refinement. Let $tau arrow 0$ along any admissible graded family and choose
spatial meshes with $h<=exp(-delta^(-6))$. Then
$delta L^(1/3)>=delta^(-1) arrow infinity$, whereas @uc-total-error
gives second-order temporal accuracy and convergence of the velocity at
positive times bounded away from zero.

== Optimality on the initial energy ball <sec-ball>

Let $cal(U)={u in dot(bold(X)):norm(u)_1<=1}$ and denote by $cal(S)_N (u)$
the strong sum for initial velocity $u$ and zero body force. The next result
distinguishes the supremum over $cal(U)$ from the limit for one fixed datum.

#block(breakable: false)[
#statement([Theorem], title: [Sharp uniform logarithmic order])[
  Under the spatial hypotheses of @thm-rough, for both divergence regimes,
  $
    sup_(u in cal(U)) norm(cal(G)_h (u))^2 asymp L, quad
    norm(cal(G)_h (u))^2=o(L) quad "for each fixed" u in dot(bold(X)).
  $ <eq-ball-order>
  Under the grading assumptions of @thm-main, for sufficiently small $tau$
  independently of $h$ and $u in cal(U)$,
  $
    sup_(u in cal(U)) cal(S)_N (u) asymp 1+delta L.
  $ <eq-ball-strong>
  Along any such sequence with $h arrow 0$, the following are equivalent:
  $delta L$ stays bounded, the strong sum stays uniformly bounded on
  $cal(U)$, and the strong sum stays bounded for each fixed $u in cal(U)$
  with a bound allowed to depend on $u$.
] <thm-ball>
]

#proof[
  *Upper bound and fixed data.* Put
  $cal(B)_h (a,b)=B_h (bb(P)_h a,bb(P)_h b)$.
  The discrete logarithmic estimate in the proof of @thm-main, together
  with @eq-Ph-stable and @eq-trilinear, gives
  #unnum[$
    norm(cal(B)_h (a,b))<= C sqrt(L) norm(a)_1 norm(b)_1, quad
    a,b in dot(bold(X)).
  $]
  Indeed the two terms are bounded by the maximum norm of one projected
  factor times the gradient norm of the other. This proves the uniform upper
  bound and, by bilinearity,
  #unnum[$
    L^(-1/2) norm(cal(G)_h (u)-cal(G)_h (v))
    <=C (norm(u)_1+norm(v)_1) norm(u-v)_1.
  $]
  For $v in dot(bold(X)) inter H^2 (Omega)^2$ the projection argument
  in @sec-failure gives $norm(bb(P)_h v-v)_1<=C h norm(v)_(H^2)$.
  Testing $A_h bb(P)_h v$ against $z_h in dot(bold(X))_h$, integrating
  the contribution of $v$ by parts and applying @eq-inverse to $z_h$ gives
  $norm(A_h bb(P)_h v)<=C norm(v)_(H^2)$. Thus @eq-discrete-GN and
  @hist-strong-load give $norm(cal(G)_h (v))<=C_v$.
  Such $v$ are dense in $dot(bold(X))$ in the gradient norm: the space
  contains the Stokes velocities for all $L^2$ loads by regularity, and a
  solenoidal field orthogonal in the gradient inner product to all those
  velocities is orthogonal in $L^2$ to every load. Approximating $u$ by
  a fixed $v$ and then letting $h arrow 0$ proves the little-$o$ assertion.

  *A family attaining the uniform order.* Choose
  $H in C_c^infinity ((1/2,4))$ equal to the identity on a neighborhood of
  $[1,3]$. For integers $m>=2$, set
  #unnum[$
    F_m (s)=sqrt(m) H(s/m), quad
    u_m=nabla^perp [r sin(theta) F_m (s)]
  $]
  in the disk of @eq-rough-datum, with zero extension. These velocities
  are smooth and solenoidal. Differentiating the Cartesian expression in
  @sec-failure with $F$ replaced by $F_m$ gives
  #unnum[$
    integral_0^(2pi) r^2 abs(nabla u_m)^2 dif theta
    = pi lr((3(F'_m)^2+(F'_m-F''_m)^2))
    <= 5pi lr(((F'_m)^2+(F''_m)^2)).
  $]
  Since the derivatives vanish off $[m/2,4m]$, setting $y=s/m$ yields
  #unnum[$
    norm(u_m)_1^2 <= 5pi integral_(m/2)^(4m) ((F'_m)^2+(F''_m)^2) dif s
    = 5pi integral_(1/2)^4 ((H')^2+m^(-2)(H'')^2) dif y.
  $]
  Hence $norm(u_m)_1<=K$ for some fixed $K>=1$.
  For $m<=j<2m$ the test $w_j$ sees only $m<=s=j+2+x<=3m$.
  There $F_m=s/sqrt(m)$, $F'_m=1/sqrt(m)$ and $F''_m=0$. Substitution
  into @eq-rough-moment and $integral_0^1 rho' dif x=0$ give
  #unnum[$
    b(u_m,u_m,w_j)=-frac(pi,m) integral_0^1 (2j+3+2x)rho(x) dif x
    <= -pi integral_0^1 rho(x) dif x < 0.
  $]
  The constant in @eq-rough-transfer is uniform in $m$ because the
  datum enters that estimate only through its gradient norm. With
  $m=floor(L/8)$ the transfer error is $O(exp(-4m))$ on the whole block.
  Bessel's inequality therefore gives
  $norm(cal(G)_h (u_m/K))^2=K^(-4) norm(cal(G)_h (u_m))^2>=c m>=c' L$
  for sufficiently small $h$. This proves @eq-ball-order. Taking the
  supremum in @eq-initial-criterion now yields @eq-ball-strong.

  *Pointwise boundedness on the ball.* Only the implication from
  bounds depending on the datum to a uniform bound needs proof.
  Index the meshes by $i$ and regard
  $Q_i=sqrt(delta_i) cal(B)_(h_i)$ as continuous bilinear maps from
  $dot(bold(X)) times dot(bold(X))$ to the common space $L^2 (Omega)^2$.
  For fixed $u in cal(U)$ the assumed strong-sum bound and
  @eq-initial-criterion give $sup_i norm(Q_i (u,u))<infinity$.
  Quadratic homogeneity extends this bound, with a constant depending on
  $u$, to every $u in dot(bold(X))$. Polarization gives pointwise boundedness of
  $P_i (a,b)=Q_i (a,b)+Q_i (b,a)$ by subtracting the diagonal terms from
  $Q_i (a+b,a+b)$. Apply the uniform boundedness principle first to
  $b mapsto P_i (a,b)$ at fixed $a$, then to $a mapsto P_i (a,dot)$ with
  values in the space of bounded linear operators. The domain
  $dot(bold(X))$ is a closed subspace of $bold(X)$ and hence complete.
  Thus $sup_i norm(P_i)_"op"<infinity$, so the diagonal
  $Q_i (u,u)=frac(1,2)P_i (u,u)$ is uniformly bounded on $cal(U)$.
  The lower bound in @eq-ball-order forces $sup_i delta_i L_i<infinity$,
  where $L_i=ln(1/h_i)$.
]

If $delta_i L_i$ is unbounded, some single fixed datum in $cal(U)$
therefore has an unbounded strong sum along the sequence. This gives
divergence along a subsequence. The family used to prove the lower
bound in @eq-ball-order varies with $h$.

= Body forces and initial singularities <sec-force>

To accommodate the body force $f$ in @eq-pde in a way that covers both
integrable densities and measure-valued loads without endpoint ambiguity, we
partition $(0,T]$ into the half-open step intervals
$
  J_n=(t_(n-1),t_n], quad 1<=n<=N.
$ <eq-step-intervals>
Extending the interval-averaging operator $I_n$ from @sec-consistency, we
define $I_n f in bold(X)'$ for an integrable weak load
$f in L^1 (0,T;bold(X)')$ by
$
  lr(⟨I_n f,v⟩)=frac(1,tau_n) integral_(t_(n-1))^(t_n)
    lr(⟨f(t),v⟩) dif t, quad v in bold(X),
$
and for a finite $L^2 (Omega)^2$-valued (or $bold(X)'$-valued) Borel measure
$mu$ on $(0,T]$ by
$
  I_n mu = frac(mu(J_n), tau_n) = frac(mu((t_(n-1),t_n]), tau_n).
$
For a load possessing a Lebesgue-integrable density, integrating over
$(t_(n-1),t_n]$, $(t_(n-1),t_n)$, or $[t_(n-1),t_n]$ yields the same value
because the endpoints have zero Lebesgue measure; for a measure with atoms at
grid nodes $t_j$ ($1<=j<=N$), the half-open convention @eq-step-intervals
assigns each atom unambiguously to step $j$. Given a decomposition $f=f_0+f_1$
into a finite Borel measure $f_0$ on $(0,T]$ and an integrable load $f_1$, we
set $I_n f=I_n f_0+I_n f_1$, and let $F_n in dot(bold(X))_h$ be the discrete
$L^2$ representative of $I_n f$ restricted to $dot(bold(X))_h$, defined by
$
  (F_n,z_h)=lr(⟨I_n f,z_h⟩), quad z_h in dot(bold(X))_h
$ <eq-force-average>
(which reduces to
$(F_n,z_h)=tau_n^(-1) integral_(t_(n-1))^(t_n) lr(⟨f(t),z_h⟩) dif t$ for
integrable loads). On any fixed mesh this Riesz representative exists even for
dual-valued loads $f(t) in bold(X)'$. We insert $F_n$ on the right-hand side of
the momentum equations in @eq-startup and @eq-CN while keeping the scalar
equation unchanged. In the two-solve elimination @eq-elimination, only the
first linear solve changes, becoming
$
  a=L_n^(-1)(bold(v)_h^(n-1)+theta_n tau_n F_n),
$ <eq-force-solve>
with the denominator untouched. Subtraction yields uniqueness just as in
@prop-energy, since both equations continue to pair with the same velocity
stage $Q_n$.

== Stability at energy regularity

#statement([Proposition], title: [Work identity and energy bound])[
  Let $f=f_0+f_1$, where $f_0$ is a finite $L^2 (Omega)^2$-valued measure on
  $(0,T]$ with total variation measure $abs(f_0)$ and
  $f_1 in L^2 (0,T;bold(X)')$. With the averaged load $F_n$ defined via
  @eq-step-intervals–@eq-force-average (so $f_0$ contributes
  $I_n f_0=f_0 (J_n)/tau_n$ before projection onto $dot(bold(X))_h$), the
  right-hand sides of @eq-energy-BE and @eq-energy-CN become $2tau_n (F_n,Q_n)$
  for arbitrary positive time steps. Writing $J_n^V$ for the two squared jump
  terms in @eq-energy-BE (and zero on Crank–Nicolson steps), we have
  $
    & max_(0<=j<=m) E^j+
      sum_(n=1)^m lr((J_n^V+tau_n norm(Q_n)_1^2+
        (2tau_n)/T abs(Sigma_n)^2)) \
    & quad <=C lr((E^0+abs(f_0)((0,t_m])^2
                  +norm(f_1)_(L^2 (0,t_m;bold(X)'))^2)),
  $ <eq-forced-stability>
  where one may take the infimum over all such decompositions $f=f_0+f_1$. In
  particular, energy stability holds for integrable $L^2$ loads and for
  impulses at arbitrary positive times (including grid nodes).
] <prop-force>

#proof[
  The SAV cancellation in @prop-energy leaves precisely the work term
  $2tau_n (F_n,Q_n)$. Let $M=max_(0<=j<=m) sqrt(E^j)$. Since $norm(Q_n)<=M$,
  the measure component contributes at most $2 M abs(f_0)((0,t_m])$ on every
  prefix, while Young's and Jensen's inequalities absorb the $f_1$ pairing into
  half the viscous dissipation and $norm(f_1)_(L^2 (0,t_m;bold(X)'))^2$.
  Summing first up to an index attaining $M$, absorbing $M^2/2$, and then
  summing through $m$ gives @eq-forced-stability on arbitrary (possibly
  nonmonotone) grids.
]

#statement([Proposition], title: [Two-sided strong estimate for arbitrary loads])[
  For any sequence of discrete loads $F_n in dot(bold(X))_h$, write
  $V_n=bold(v)_h^n$, $G_n=B_h (Y_n,Y_n)$, and $D_n^S=overline(partial)_tau S_h^n$,
  and set
  $
    cal(W)_m=sum_(n=1)^m tau_n lr((norm(F_n-beta_n Sigma_n G_n)^2+abs(D_n^S)^2)).
  $
  With $cal(S)_m$ denoting the sum in @eq-main-strong truncated at $m$,
  $
    & cal(S)_m+norm(V_m)_1^2+sum_(n=1)^(min(2,m)) norm(V_n-V_(n-1))_1^2
      =norm(V_0)_1^2+cal(W)_m, \
    & 1/2 cal(W)_m<=cal(S)_m<=norm(V_0)_1^2+cal(W)_m.
  $ <eq-effective-load>
  These relations hold on every positive grid, even for dual loads whose $L^2$
  representatives are not uniformly bounded in $h$.
] <prop-effective-load>

#proof[
  Squaring the momentum equation
  $F_n-beta_n Sigma_n G_n=overline(partial)_tau V_n+A_h Q_n$ and multiplying by
  $tau_n$ produces the cross term
  $norm(V_n)_1^2-norm(V_(n-1))_1^2+(2theta_n-1)norm(V_n-V_(n-1))_1^2$, where
  $theta_n=1$ for $n=1,2$ and $theta_n=1/2$ for $n>=3$. Adding
  $tau_n abs(D_n^S)^2$ and summing yields the identity and the upper bound; the
  lower bound follows from
  $norm(overline(partial)_tau V_n+A_h Q_n)^2<=2(norm(overline(partial)_tau V_n)^2+norm(A_h Q_n)^2)$.
]

== A temporal criterion for weak loads

#statement([Proposition], title: [Second order from the Galerkin trajectory])[
  Let $f in L^1 (0,T;bold(X)')$, and retain the spaces, initial data, and
  graded grids of @thm-original. Suppose the forced semidiscrete solutions $U$
  belong locally to $H^2 ((0,T];bold(X))$ and satisfy, uniformly in $h$,
  $
    & sup_(0<t<=T) (norm(U(t))_1+t^(1/4) M(U(t))) \
    & quad +integral_0^T t^3 (norm(U''(t))_1^2+norm(U'(t))_1^4) dif t <= C,
  $ <eq-force-trajectory>
  with $M$ as in @eq-X-d. Then @uc-nodal-stability and @uc-local-error hold for
  sufficiently small $tau$ independent of $h$; in particular, both the velocity
  error relative to $U$ and the scalar error converge at second order in time.
] <prop-force-trajectory>

#proof[
  Exact interval averaging cancels the prescribed load in
  @eq-averaged-residual. The uniform $H^1$ bound controls both startup defects,
  while local absolute continuity of $U'$ on $(0,T]$ justifies the integral
  remainder in @eq-residual-integral on the remaining patches. Together with
  the weighted $M(U)$ bound supplying @eq-X-d, these provide every ingredient
  needed for @eq-D-majorant and the two induction arguments of
  @sec-nodal-closure. The scalar bound follows directly from @uc-local-error
  and $abs(S_h (t_n))<=1$.
]

== Second order under weighted regularity

Temporal and spatial regularity of the body force can be traded off against
each other. Writing $H=L^2 (Omega)^2$ in this section, we assume
$f in L^2 (0,T;H)$ together with distributional decompositions $f'=a+b$ and
$a'=c+d$ on $(0,T)$ satisfying
$
  & integral_0^T t^2 (norm(a)^2+norm(b)^2) dif t \
  & quad +integral_0^T t^3 (norm(c)_(bold(X)')^2+norm(b)_1^2+t norm(d)^2) dif t
  < infinity, quad b(t) in dot(bold(X)) quad "a.e."
$ <eq-force-class>
Notice that only the component $b$ must be solenoidal, and its time derivative
is never invoked. Two simple sufficient special cases illustrate @eq-force-class:
taking $b=f'$ works whenever $t f' in L^2 (0,T;H)$ and
$t^(3/2) f' in L^2 (0,T;dot(bold(X)))$, while taking $a=f'$, $d=f''$, and
$b=c=0$ requires no spatial derivatives or divergence condition at all, provided
$
  f, quad t f', quad t^2 f'' in L^2 (0,T;H).
$
In particular, @eq-force-class covers singular forces such as $f(t)=t^(-q)g$
for arbitrary $g in H$ and $0<q<1/2$ (all three squared integrands scale as
$t^(-2q)$), and even borderline logarithmic singularities
$t^(-1/2) (1+ln(T/t))^(-r) g$ for $r>1/2$, with no value of $f$ prescribed at
$t=0$.

#statement([Theorem], title: [Forced convergence and strong stability])[
  Under @eq-force-average, @eq-force-class, and all hypotheses of @thm-original
  on the data, spaces, and time grids, the conclusions @uc-nodal-stability,
  @uc-local-error, @uc-total-error, and @eq-main-nodes remain valid without any
  mesh coupling. In place of @uc-time-stability, the discrete time differences
  satisfy
  $
    max_n lr((norm(overline(partial)_tau bold(v)_h^n-F_n)_(-1,h)
                  +abs(overline(partial)_tau S_h^n)))<=C, \
    max_n sigma(t_n)^(1/2) norm(overline(partial)_tau bold(v)_h^n)_(-1,h)<=C.
  $ <eq-force-time>
  Moreover, with $I_h$ and $cal(S)_N$ as in @thm-main,
  $
    I_h<=C lr((cal(S)_N+integral_0^delta norm(f(t))^2 dif t)), quad
    cal(S)_N<=C(1+I_h),
  $ <eq-force-criterion>
  so the necessary and sufficient initial-load criterion for strong stability
  remains intact, with constants depending also on the force norms in
  @eq-force-class.
] <thm-forced>

#proof[
  *Step 1 (Weighted semidiscrete derivatives).* Set $U=bold(v)_h$, $y=U'$,
  $eta=y'$, and $A=A_h$, with all time derivatives taken on positive-time
  subintervals. For $y+A U+B_h (U,U)=bb(P)_h f$, the standard $L^2$ energy test
  controls $sup_t norm(U)$ and $integral_0^T norm(U)_1^2 dif t$. Testing by
  $A U$ adds $C norm(f)^2$ to the right-hand side of @eq-app-H1-diff after
  absorbing the load, and the same Gronwall argument combined with the momentum
  equation gives
  $
    sup_t norm(U)_1^2 + integral_0^T (norm(A U)^2+norm(y)^2) dif t <= C,
  $ <eq-force-base>
  which guarantees global continuation of the finite-dimensional Galerkin
  trajectory (local existence following from the integral formulation for a
  locally Lipschitz polynomial vector field with integrable forcing).

  Writing $L_U z=B_h (U,z)+B_h (z,U)$, the first time derivative solves
  $eta+A y+L_U y=bb(P)_h (a+b)$. Testing by $A y$, invoking
  @eq-app-linear-strong, and multiplying by $t^2$, we absorb the resulting
  terms $t norm(y)_1^2$ and $t^2 norm(y)_1^2$ simultaneously via
  $
    t norm(y)_1^2=t(A y,y)<=epsilon t^2 norm(A y)^2+C_epsilon norm(y)^2,
  $
  thereby avoiding any separate requirement on $t^(1/2) f'$. Integrating in
  time and substituting back into the differentiated equation yields
  $
    sup_t t^2 norm(y)_1^2+
    integral_0^T t^2 (norm(A y)^2+norm(eta)^2) dif t<=C, quad
    integral_0^T t norm(y)_1^2 dif t<=C.
  $ <eq-force-y>
  For both $z=y$ and $z=f$, integrating $(t norm(z)^2)'$ yields
  $sup_t t norm(z)^2<=C$ from $z,t z' in L^2 (0,T;H)$, and absorption in the
  semidiscrete equation gives $sup_t t norm(A U)^2<=C$.

  *Step 2 (Shifting out the rough component $b$).* Let $b_h=bb(P)_h b$ and
  $z=eta-b_h$. In distributions on $(0,T)$,
  $
    z'+A z+L_U z=c_h+bb(P)_h d-A b_h-L_U b_h-2 B_h (y,y),
  $ <eq-force-shift>
  where $c_h$ is the restriction of $c$ to $dot(bold(X))_h$; no time derivative
  of $b$ enters @eq-force-shift. By @eq-Ph-stable, $norm(b_h)_1<=C norm(b)_1$,
  so every term on the right-hand side except $bb(P)_h d$ has squared dual norm
  integrable against $t^3$ by @eq-B111, @eq-app-forcing-dual, and @eq-force-y,
  while $integral_0^T t^2 norm(z)^2 dif t<=C$. Testing @eq-force-shift by
  $t^3 z$, applying @eq-app-linear-energy, and bounding the remaining term via
  $
    2t^3 abs((d,z)) <= t^4 norm(d)^2+t^2 norm(z)^2
  $
  controls both the weight derivative and the lower-order terms. Adding $b_h$
  back gives
  $
    sup_t t^3 norm(z)^2 + integral_0^T t^3 norm(eta)_1^2 dif t<=C.
  $ <eq-force-eta>
  On each fixed finite element space, these tests are justified by local
  absolute continuity of $U$, $y$, and $z$ away from zero. Integrations
  starting at $t=0$ are obtained by passing along a sequence of lower endpoints
  tending to zero where the weighted boundary terms vanish; such a sequence
  exists for any nonnegative quantity $H(t)$ satisfying
  $integral_0^T H(t)/t dif t<infinity$ (using fixed-space norm equivalence and
  @eq-force-base for the $t^2 A y$ test before taking the $h$-uniform bound).

  *Step 3 (Spatial comparison).* The same weighted bounds hold for the Stokes
  eigenfunction Galerkin approximations, since spectral projections contract
  the $H^1$ seminorm on solenoidal fields, so the compactness argument of
  @lem-spatial carries over with the fixed load $f$. Setting
  $g=f-u_t-(u dot nabla)u$, we have $norm(g(t))<=C t^(-1/2)$ and, since $s g'$
  is square-integrable (using $M(u)<=C t^(-1/4)$ and @eq-force-y for the
  convective derivative),
  $
    integral_(t/2)^t norm(g'(s)) dif s <= C t^(-1/2).
  $
  Because $u_t in H^1 (H)$ on compact positive-time subintervals, $g$ is
  locally absolutely continuous in $H$, and this integral bound is precisely
  what the integration by parts in @lem-spatial requires; the spatial error
  bound @eq-spatial-error therefore follows unchanged.

  *Step 4 (Temporal closure, high frequencies, and the initial load).*
  We now invoke @prop-force-trajectory: writing
  $t^3 norm(y)_1^4=(t^2 norm(y)_1^2)(t norm(y)_1^2)$ makes the quartic term
  integrable by @eq-force-y, while the remaining bounds in @eq-force-trajectory
  follow from @eq-force-eta, @eq-discrete-GN, and the bound on $t^(1/2) A U$.
  The two rate estimates in @eq-force-time follow from the discrete equations,
  @prop-force, and the bound
  $norm(F_n)<=C tau_n^(-1) integral_(t_(n-1))^(t_n) t^(-1/2) dif t<=2 C t_n^(-1/2)$.

  In the spectral-band proof of @eq-main-nodes, the low-frequency estimate
  @eq-band-low is unchanged, while the high-frequency endpoint recurrence
  acquires the forcing contribution $tau_n L_n^(-1) F_n$. Since $2alpha>1$,
  grading implies
  $
    sum_(n=1)^N tau_n^(-1)
    <=2/delta+C tau^(-2) integral_(t_2)^T t^(-2alpha) dif t<=C/delta,
  $
  so on every high band $lambda delta>1$, @eq-band-agmon and Cauchy–Schwarz
  bound the additional $L^infinity$ contribution by
  $
    C lambda^(-1/2) sum_(n=1)^N norm(F_n)
    <=C (lambda delta)^(-1/2) norm(f)_(L^2 (0,T;H)),
  $
  which sums uniformly over $lambda delta>1$. Finally, Jensen's inequality
  bounds $sum_n tau_n norm(F_n)^2$ by $norm(f)_(L^2 (0,T;H))^2$, and the
  positive-time $L^infinity$ bound gives $sum_n tau_n norm(G_n)^2<=I_h+C$ as
  in @sec-strong. The upper inequality in @eq-effective-load then yields
  $cal(S)_N<=C(1+I_h)$. Conversely, @eq-force-time ensures
  $beta_1 S_h^1>=1/2$ for sufficiently small $tau$, whence the first momentum
  equation gives $I_h<=8delta norm(F_1)^2+8 cal(W)_N$; applying
  @eq-effective-load and $delta norm(F_1)^2<=integral_0^delta norm(f)^2 dif t$
  completes @eq-force-criterion.
]

In a pointwise divergence-free kernel, both the continuous and discrete
velocities are unaffected by irrotational (gradient) body forces
(pressure-robustness @JLMNR2017), so the hypotheses of @thm-forced need hold
only for some representative of $f$ modulo gradients. For weakly
divergence-free spaces, by contrast, the full body force enters the spatial
comparison.

== Why energy regularity alone does not give second order

To see why @thm-forced cannot dispense with temporal regularity away from
$t=0$, choose a nonzero vector $z in dot(bold(X))_h$ on a fixed mesh and an
interior time $s in (0,T)$. Construct a mesh satisfying @eq-grading by grading
on $[0,s]$ and appending uniform steps of size $k asymp tau$ on $[s,T]$.
Setting $a(t)=(t-s)_+^r$ with $1/2<r<1$ and prescribing the load
$
  f=a' z+a A_h z+a^2 B_h (z,z) in L^2 (0,T;H)
$
yields the exact Galerkin solution $U(t)=a(t)z$ with zero initial datum. Since
the numerical velocity vanishes identically up to $s$, its first linear
extrapolation after $s$ vanishes as well. Integrating over the step $[s,s+k]$
gives the endpoint error
$
  V-U(s+k)=(I+k A_h/2)^(-1)
    lr(( (1/(r+1)-1/2) k^(r+1) A_h z + k^(2r+1)/(2r+1) B_h (z,z) )).
$
Dividing by $k^(r+1)$ yields a nonzero limit proportional to $A_h z$, showing
that even at fixed spatial resolution, exact interval averaging and
$L^2 (0,T;H)$ regularity of $f$ alone cannot guarantee second-order nodal
convergence.

= Pressure recovery and error estimates <sec-pressure>

We normalize all pressures to have zero spatial mean. For nonsmooth initial
data or singular body forces, a pressure trace at $t=0$ need not exist.
We associate one pressure to each interval $J_n=(t_(n-1),t_n]$ and compare it
with the exact interval mean. We also estimate the error in the pressure
integral over arbitrary time windows.

Sonner and Richter @SonnerRichter2020 analyze the Crank–Nicolson time
discretization on quasi-uniform time grids. Without nonlocal compatibility
conditions, they obtain weighted second-order estimates in the spatial
$H^1$ norm of the pressure after startup. One implicit Euler step gives an
$L^2$-in-time estimate for interval means, and two give an
$L^infinity$-in-time estimate for midpoint values. Both results require
initial velocity in $V^2$ in their notation, smooth boundaries, suitable
forcing regularity and a sufficiently small time step.

On our graded grids, the ratio of the largest to the smallest step is at
least $tau/delta asymp (tau/T)^(1-kappa)$ and grows without bound as
$tau arrow 0$. We start with a solenoidal $H_0^1$ velocity and allow singular
loads. We recover the pressure from the full mixed system
@BoffiBrezziFortin2013 and measure its error in the spatial $L^2$ norm.

== Recovery from the mixed equations

Throughout this section we set $k_n=tau_n$, $V_n=bold(v)_h^n$,
$U(t)=bold(v)_h (t)$, $u(t)=bold(v)(t)$, $D_n V=(V_n-V_(n-1))/k_n$, and retain
the half-open step intervals $J_n=(t_(n-1),t_n]$ and interval-averaging
operator $I_n$ of @sec-force (so $I_n mu=mu(J_n)/k_n$ for a finite measure
$mu$ on $(0,T]$, while $I_n$ agrees with the usual Lebesgue integral average
$k_n^(-1) integral_(t_(n-1))^(t_n) dot dif t$ for integrable densities,
independent of endpoint inclusion). Let $ell_n=I_n f$ be the averaged weak load
on the full velocity space $bold(X)_h$ before restriction to $dot(bold(X))_h$.
Because $F_n$ in @eq-force-average is the discrete $L^2$ representative of
$ell_n$ restricted to $dot(bold(X))_h$ under the same convention
$J_n=(t_(n-1),t_n]$, the residual excluding the pressure term vanishes
identically on $dot(bold(X))_h$ even when $f$ contains atomic measures
supported at grid nodes $t_j$. Consequently, there exists a unique discrete
pressure $P^n in Q_h$ satisfying
$
  (D_n V,v)+(nabla Q_n,nabla v)+beta_n Sigma_n b(Y_n,Y_n,v)
       -(P^n,nabla dot v)=lr(⟨ell_n,v⟩)
$ <eq-press-momentum>
for every $v in bold(X)_h$: the kernel-vanishing residual factors uniquely
through the $L^2$ projection of $nabla dot v$ onto $Q_h$, which is surjective
by discrete inf-sup stability, and $P^n$ is the Riesz representative of the
induced functional on $Q_h$. This recovery applies for every positive step size
and every weak load, including the measure-valued loads of @prop-force.

To recover $P^n$ within the two-solve elimination of @sec-scheme, put
$c=theta_n k_n$, $r=beta_n Sigma_n$, and
$L(w,v)=(w,v)+c(nabla w,nabla v)$, choosing $lambda=c$ for a stage formulation
or $lambda=k_n$ for an endpoint formulation. Solve two linear mixed Stokes
systems sharing the same velocity-independent symmetric saddle-point matrix
(whose reduction to $dot(bold(X))_h$ is $L_n=I+c A_h$, reusable across steps
whenever $c=theta_n k_n$ is unchanged) for
$(a,p_a),(d,p_d) in dot(bold(X))_h times Q_h$ satisfying, for every
$v in bold(X)_h$,
$
  L(a,v)-(p_a,nabla dot v)
    &=(V_(n-1),v)-(lambda-c)(nabla V_(n-1),nabla v)
       +lambda lr(⟨ell_n,v⟩), \
  L(d,v)-(p_d,nabla dot v)&=b(Y_n,Y_n,v).
$ <eq-press-solves>
Notice that the full weak functionals $lr(⟨ell_n,v⟩)$ and $b(Y_n,Y_n,v)$ must
be kept on the right-hand sides; replacing them by $L^2$ pairings with the
kernel-projected loads $F_n,G_n$ from @eq-elimination and @eq-force-solve would
discard the pressure contribution of any gradient force. With
$D_n V=(a-V_(n-1))/lambda-r d$ and $Q_n=V_(n-1)+c D_n V$, subtracting
$lambda r$ times the second equation from the first and dividing by $lambda$
recovers @eq-press-momentum with
$
  P^n=p_a/lambda-r p_d.
$ <eq-press-unscale>
In the endpoint formulation ($lambda=k_n$), the numerator pairing in
@eq-elimination uses $theta_n a+(1-theta_n)V_(n-1)$; in a coupled stage solve,
the single Lagrange multiplier equals $c P^n$.

Consider in particular an added gradient force $nabla chi$ with mean-zero
potential $chi$, which shifts the exact pressure by $chi$. Whenever
$I_n chi in Q_h$ on every step, the discrete pressure shifts identically by
$I_n chi$ while $(V_n,S_h^n)$ remains unchanged. Under the divergence inclusion
@eq-original-divergence-inclusion, the same invariance holds for every
$chi in L^1 (0,T;Q)$ with pressure shift $Pi_Q I_n chi$ (where $Pi_Q$ is the
$L^2$ projection onto $Q_h$), because $I_n chi$ and $Pi_Q I_n chi$ pair
identically with $nabla dot bold(X)_h$. On any cumulative grid window
$(t_l,t_m]=union_(n=l+1)^m J_n$, a density $chi in L^1 (0,T;Q)$ therefore
contributes $(I-Pi_Q) integral_(t_l)^(t_m) chi(t) dif t$ to the cumulative
pressure error, while a finite $Q$-valued Borel measure $chi$ on $(0,T]$
contributes $(I-Pi_Q) chi((t_l,t_m])$. By contrast, for zero background
data, a single impulse $chi_0 delta_(t_*)$ with nonzero potential
$chi_0 in Q_h$ at $t_* in J_n=(t_(n-1),t_n]$ produces a discrete pressure
$P^n=chi_0/k_n$ on step $n$ (and zero on all other steps), which contributes
$k_n norm(P^n)^2=norm(chi_0)^2/k_n$ to the squared discrete $L^2$-in-time norm
$norm(P)_k^2$ (hence $norm(chi_0)/sqrt(k_n)$ to the norm $norm(P)_k$ itself;
for nonzero background data, $chi_0/k_n$ represents the pressure increment,
whose square also couples with the background pressure). Moreover, the exact
primitive jumps at $t_*$, whereas the piecewise-affine discrete primitive is
continuous. Energy stability for measure-valued loads therefore does not
directly carry over to the pressure error bounds below, which retain the
regularity hypotheses on the full load from @thm-original and @thm-forced.

== A bound on every time window

Set $e_n=u(t_n)-V_n$ and $overline(p)_n=I_n p$, and measure the momentum
residual on the _full_ velocity space $bold(X)_h$ by
$
  r_n (v) & =(nabla (I_n u-Q_n),nabla v) \
    & quad + I_n b(u,u,v)-beta_n Sigma_n b(Y_n,Y_n,v), \
  R_n & =sup_(v in bold(X)_h, v!=0) abs(r_n (v))/norm(v)_1, quad
  A_n=inf_(q in Q_h) norm(overline(p)_n-q),
$ <eq-press-defect>
where $A_n$ denotes the scalar best-approximation error on step $n$ (not to be
confused with the discrete Stokes operator $A_h$). For any step-indexed
sequence $a$, write $norm(a)_(k,l,m)^2=sum_(n=l+1)^m k_n norm(a_n)^2$ and
$norm(a)_k=norm(a)_(k,0,N)$. Subtracting @eq-press-momentum from the
step-averaged continuous momentum equation gives
$
  (overline(p)_n-P^n,nabla dot v)=(D_n e,v)+r_n (v), quad v in bold(X)_h.
$ <eq-press-subtract>
The same identity holds when comparing against the semidiscrete mixed Galerkin
solution $(U,p_h)$, in which case $A_n=0$.

#statement([Theorem], title: [Pressure on arbitrary windows])[
  For any grid window $0<=l<m<=N$, let
  $cal(P)_(l,m)=integral_(t_l)^(t_m) p(t) dif t-sum_(n=l+1)^m k_n P^n$. Then
  $
    norm(cal(P)_(l,m)) <= C lr((norm(e_m-e_l)
      +sqrt(t_m-t_l) norm(R+A)_(k,l,m))).
  $ <eq-press-window>
  Under @prop-force-trajectory, the purely temporal window error relative to
  the mixed Galerkin pressure $p_h$ satisfies
  $
    norm(integral_(t_l)^(t_m) p_h (t) dif t-sum_(n=l+1)^m k_n P^n)
    <= C tau^2 sigma(t_m)^(2alpha-3/2).
  $ <eq-press-temporal>
  Under @thm-original or @thm-forced (with the full force), setting $H_0=h$,
  $H_j=min(h,h^2 sigma(t_j)^(-1/2))$ for $j>=1$, and $mu=2alpha-3/2$ gives
  $
    norm(cal(P)_(l,m)) <= C lr((H_l+H_m+tau^2 sigma(t_m)^mu
      +sqrt(t_m-t_l) (h+norm(A)_(k,l,m)))).
  $ <eq-press-local>
  In particular, with the first-order pressure approximation of @sec-space for
  either divergence regime,
  $
    max_(0<=l<m<=N) norm(cal(P)_(l,m))<=C(h+tau^2),
  $ <eq-press-cumulative>
  with no mesh coupling or initial-load condition.
] <thm-press-window>

#proof[
  *Step 1 (Window summation).* For any $q_h in Q_h$, summing @eq-press-subtract
  over $l+1<=n<=m$ with weights $k_n$ and applying discrete inf-sup stability
  to $q_h-sum_(n=l+1)^m k_n P^n$ bounds $norm(cal(P)_(l,m))$ by
  $
    C lr((norm(e_m-e_l)+sum_(n=l+1)^m k_n R_n+
      norm(integral_(t_l)^(t_m) p(t) dif t-q_h))).
  $
  Choosing $q_h$ as the weighted sum of stepwise best $L^2$ approximants and
  applying Cauchy–Schwarz yields @eq-press-window.

  *Step 2 (Temporal defects on the full space).* Denote by $r_n^t$ the defect
  with $u$ replaced by $U$, and by $R_n^t$ its full dual norm over $bold(X)_h$.
  We show that
  $
    norm(R^t)_(k,0,m)<=C tau^2 sigma(t_m)^mu.
  $ <eq-press-temporal-defect>
  The integral remainder bound @eq-residual-integral holds for every
  $v in bold(X)_h$ when the stiffness pairing and original skew trilinear form
  replace $A_h$ and $B_h$, since the Hölder estimate behind @eq-B111 applies to
  unrestricted tests. The stiffness discrepancy is controlled by
  @uc-dissipation and @uc-local-error. Splitting the convective discrepancy
  into $beta_n zeta_n (b(X_n,X_n,v)-b(Y_n,Y_n,v))$ and
  $beta_n (zeta_n-Sigma_n)b(Y_n,Y_n,v)$, the second term is controlled by the
  scalar error dissipation and the uniform $H^1$ bound on $Y_n$. For the first
  term, both @eq-B-linear and @eq-B-product hold for unrestricted tests
  $v in bold(X)_h$; in the pointwise divergence-free case the quadratic term
  $b(d_n,d_n,v)$ uses only $nabla dot d_n=0$ (never $nabla dot v$), while in
  the weakly divergence-free case @eq-quadratic-improvement likewise holds over
  all $v in bold(X)_h$. Combining @eq-D-majorant, @eq-integrable-coefficient,
  @uc-local-error, and the $O(delta)$ startup contribution yields
  @eq-press-temporal-defect and hence @eq-press-temporal.

  *Step 3 (Spatial defects).* From the continuous and semidiscrete base
  estimates, $u_t$ and $U'$ are uniformly bounded in $L^2 (0,T;L^2)$. For
  $t<=h^2$, integrating these derivatives and using
  $norm(u(0)-U(0))<=C h$ gives $norm(u(t_j)-U(t_j))<=C h$; for $t>h^2$,
  @eq-spatial-error gives $O(h^2 sigma(t_j)^(-1/2))$, establishing
  $norm(u(t_j)-U(t_j))<=C H_j$. We also claim
  $
    integral_0^T norm(u-U)_1^2 dif t<=C h^2.
  $ <eq-press-spatial-energy>
  With $g=f-u_t-(u dot nabla)u in L^2 (0,T;L^2)$ and $r,d$ as in @lem-spatial,
  Stokes approximation, best $L^2$ approximation, and the inverse inequality
  yield $norm(r)_1+norm(u-bb(P)_h u)_1<=C h norm(g)$. Testing the equation for
  $d$ by $d$ and applying the individual bounds in @eq-B-linear gives
  $
    dif/(dif t) norm(d)^2+norm(d)_1^2
      <=C h^2 norm(g)^2+C t^(-1/2)norm(u-U)^2.
  $
  Integrating from $d(0)=0$ using $norm(u-U)<=C h$ proves
  @eq-press-spatial-energy. By Jensen's inequality and the uniform $H^1$ bounds
  on $u$ and $U$, the spatial part $r_n-r_n^t$ contributes at most $C h$ to the
  weighted $L^2$-in-time norm. Finally, since $p$ is the continuous Stokes
  pressure for the load $g$, we have $norm(p)_(L^2 (0,T;H^1))<=C$, whence
  $norm(A)_k<=C h$ under the pressure approximation hypothesis. Applying the
  triangle inequality and @eq-press-window completes the proof.
]

== Interval means without a bound on the first convective load

The discrete kernel dual norm @eq-dual does not by itself control non-solenoidal
velocity tests in @eq-press-subtract. To estimate individual interval means
without assuming a bound on $I_h$, we transfer kernel bounds to the full test
space via a Stokes–Neumann decomposition that keeps track of the boundary
trace. Specifically, we assume for this subsection that for every
$v in bold(X)$, the mean-zero Neumann problem $Delta phi=nabla dot v$ in
$Omega$, $partial_n phi=0$ on $partial Omega$ satisfies the $H^2$ bound
$norm(phi)_(H^2)<=C norm(v)_1$, which holds on every convex polygon
@GrisvardConvex. Set $epsilon_h=0$ for a pointwise divergence-free kernel, and
for a weakly divergence-free kernel define
$
  epsilon_h=h^(-1) sup_(norm(phi)_(H^2)=1)
    inf_(q in Q_h) norm(phi-q)
$ <eq-press-epsilon>
over mean-zero Neumann potentials. For continuous piecewise-linear pressures
(such as Taylor–Hood), nodal interpolation and mean subtraction give
$epsilon_h<=C h$.

#statement([Theorem], title: [Mean pressure and velocity time differences])[
  Under @thm-original or @thm-forced (with the full force),
  $
    sum_(n=1)^N k_n (norm(D_n V)^2+norm(P^n)^2)<=C,
  $ <eq-press-rate>
  without the Neumann regularity assumption. Under that Neumann assumption,
  writing $B=h+tau^2+norm(A)_k$, we have
  $
    norm(overline(p)-P)_k^2<=C(B^2+B+h+epsilon_h^2).
  $ <eq-press-general>
  In particular, whenever $norm(A)_k<=C h$ and $epsilon_h<=C sqrt(h)$, the
  step-weighted discrete $L^2$-in-time interval-mean error satisfies
  $
    norm(overline(p)-P)_k<=C(sqrt(h)+tau),
  $ <eq-press-mean>
  with all constants independent of the initial convective load $I_h$ (while
  retaining the remaining hypotheses of @thm-original or @thm-forced).
] <thm-press-mean>

#proof[
  *Step 1 (Isolating the first interval).* From @eq-startup-errors and
  $U' in L^2 (0,T;L^2)$,
  $
    delta norm(D_1 V)^2<=2/delta norm(V_1-U(delta))^2
       +2 integral_0^delta norm(U')^2 dif t<=C.
  $
  Summing the squared momentum identity of @prop-effective-load starting from
  $n=2$, where the initial $H^1$ seminorm is $norm(V_1)_1<=C$ and the loads for
  $n>=2$ have a uniformly bounded weighted square sum by @sec-strong and
  @sec-force, establishes the velocity bound in @eq-press-rate even when
  $delta norm(A_h V_1)^2$ is arbitrarily large. Discrete inf-sup stability in
  @eq-press-momentum then gives
  $norm(P^n)<=C(1+norm(D_n V)+norm(ell_n)_(bold(X)'))$ by the uniform $H^1$
  bounds on $Q_n,Y_n$ and the scalar bound, and Jensen's inequality completes
  @eq-press-rate.

  *Step 2 (Transfer from kernel tests to full tests).* Fix a step $n$ and
  abbreviate $d=D_n e$, $M=norm(I_n u_t)+norm(D_n V)$, and $a=R_n+C A_n$.
  Testing @eq-press-subtract against any $w_h in dot(bold(X))_h$ yields
  $abs((d,w_h))<=a norm(w_h)_1$. Let $z$ be the velocity of the continuous
  Dirichlet Stokes problem with right-hand side $d$. Writing
  $Z=norm(z)_1$ and $J=norm(partial_n z)_(L^2 (partial Omega))$, expanding
  $Z^2=(d,Pi_h z)+(d,z-Pi_h z)$ with @eq-fortin-approx, and applying the
  multiplicative trace inequality together with Stokes regularity gives
  $
    Z<=C(a+h M), quad J^2<=C Z M.
  $ <eq-press-trace>
  Now let $v in bold(X)_h$ be arbitrary, let $phi$ be its mean-zero Neumann
  potential, and set $w=v-nabla phi$. Then $nabla dot w=0$ and $w dot n=0$ on
  $partial Omega$ (though its tangential trace need not vanish). By Green's
  formula, the auxiliary Stokes pressure drops out and
  $
    (d,v)=(d,nabla phi)+(nabla z,nabla w)
      -integral_(partial Omega) partial_n z dot w dif s.
  $
  Because $I_n u_t$ is solenoidal with zero normal trace, integrating the first
  term by parts yields $(d,nabla phi)=(nabla dot D_n V,phi-q_h)$ for every
  $q_h in Q_h$. This vanishes when $dot(bold(X))_h subset dot(bold(X))$, and is
  bounded by $C epsilon_h M norm(v)_1$ otherwise (applying the inverse
  inequality only to $D_n V$). Hence
  $
    abs((d,v))<=C(Z+J+epsilon_h M) norm(v)_1,
  $
  and inf-sup stability in @eq-press-subtract yields
  $
    norm(overline(p)_n-P^n)^2<=C lr((a^2+a M+(h+h^2+epsilon_h^2)M^2)).
  $ <eq-press-one>
  Since @eq-press-rate and Jensen's inequality give $sum_n k_n M_n^2<=C$ while
  $norm(a)_k<=C B$ from the proof of @thm-press-window, weighted
  Cauchy–Schwarz yields @eq-press-general and @eq-press-mean.
]

When comparing against the same-space Galerkin pressure $p_h$ under
@prop-force-trajectory alone, $d=D_n (U-V)$ lies in $dot(bold(X))_h$; testing
by $d$ and applying the inverse inequality gives $norm(d)<=C h^(-1) R_n^t$, so
full inf-sup stability yields the fixed-mesh second-order estimate
$
  norm(I p_h-P)_k<=C h^(-1) tau^2,
$ <eq-press-fixed>
where $(I p_h)_n=I_n p_h$. Under the Neumann estimate and $epsilon_h<=C h$,
the factor $h^(-1)$ improves to $h^(-1/2)$: setting $M=norm(d)$ and $a=R_n^t$
in @eq-press-trace and noting that $d$ itself satisfies the discrete divergence
tests gives $Z<=C a$ and $J<=C h^(-1/2) a$. These estimates account for the
second-order temporal rates observed on fixed spatial meshes, while the uniform
bounds of @thm-press-window and @thm-press-mean require no $tau$–$h$ relation.

== Comparison with the time-dependent pressure

Let $P_(h,tau)$ denote the piecewise-constant function equal to $P^n$ on
$(t_(n-1),t_n]$. For point samples we always take the continuous
representative of $p$ on $(0,T]$. Its existence under the hypotheses below
follows from the first step of the proof. No value at $t=0$ is needed.

#statement([Theorem], title: [Arbitrary intervals and point samples])[
  Under the hypotheses of @eq-press-cumulative (with the full body force),
  $
    sup_(0<=s<t<=T) norm(integral_s^t (p(r)-P_(h,tau) (r)) dif r)<=C(h+tau^2),
  $ <eq-press-primitive>
  and consequently
  $
    norm(p-P_(h,tau))_(H^(-1) (0,T;Q))<=C(h+tau^2).
  $ <eq-press-negative>
  Under the hypotheses of @eq-press-mean, for either right-endpoint samples
  $c_n=t_n$ or midpoint samples $c_n=(t_(n-1)+t_n)/2$,
  $
    norm(sigma^(1-alpha) (p-P_(h,tau)))_(L^2 (0,T;Q))
    +norm((sigma(t_n)^(1-alpha) (p(c_n)-P^n))_n)_k<=C(sqrt(h)+tau).
  $ <eq-press-weight>
] <thm-press-time>

#proof[
  *Step 1 (Time regularity of the continuous pressure).* Since the continuous
  Stokes pressure map is bounded from $L^2$ to $H^1 slash RR$ and the load
  $g=f-u_t-(u dot nabla)u$ satisfies $norm(g(t))<=C t^(-1/2)$ and
  $t g' in L^2 (0,T;L^2)$ by the weighted derivative argument of @sec-force
  (including $f=0$), we have
  $
    "ess" sup_(0<t<=T) t^(1/2) norm(p(t))_(H^1)
    +norm(t p')_(L^2 (0,T;H^1))<=C.
  $
  Thus $p in H^1 (a,T;H^1 (Omega))$ for every $0<a<T$. The continuous
  representatives on $[a,T]$ agree on overlaps and give a unique
  $H^1 (Omega)$-valued continuous representative on $(0,T]$. The same
  weighted bound holds at every positive time for this representative.
  We also derive the pointwise $L^2$ estimate
  $
    norm(p'(t))<=C t^(-3/2) quad "a.e. in " (0,T).
  $ <eq-press-pt>
  From the decomposition @eq-force-class and the continuous limit of
  @eq-force-eta, the shifted acceleration $z=u_(t t)-b$ satisfies
  $norm(z(t))<=C t^(-3/2)$ a.e. (the spectral projections of $b$ converge
  strongly in $L^2$ on compact positive-time subintervals, and the bound on $z$
  passes by weak-star compactness). Thus the rough component $b$ cancels in the
  distributional identity
  $
    g'=a-z-partial_t ((u dot nabla)u).
  $
  Because $t^2 a' in L^2 (0,T;bold(X)')$, integrating from $t$ to $T$ yields
  $
    norm(a(t))_(bold(X)')<=norm(a(T))_(bold(X)')+
    (integral_t^T r^(-4) dif r)^(1/2) norm(r^2 a')_(L^2 (0,T;bold(X)'))
    <=C t^(-3/2),
  $
  where the trace at $T$ is controlled by the local $H^1 (T/2,T;bold(X)')$
  norm, while $norm(partial_t ((u dot nabla)u))<=C M(u) norm(u_t)_1<=C t^(-5/4)$.
  Since the Stokes pressure map is also bounded from $bold(X)'$ to $Q$ by the
  energy test and continuous inf-sup stability, applying it to $g'$ establishes
  @eq-press-pt.

  *Step 2 (Off-grid intervals and negative time norm).* The discrete primitive
  $t mapsto integral_0^t P_(h,tau) (r) dif r$ is affine on each cell
  $J_n=(t_(n-1),t_n]$, so we compare it with the exact primitive by linearly
  interpolating the endpoint errors and bounding the linear interpolation error
  of $integral_0^t p(r) dif r$ (where $p$ is Lebesgue-integrable under the
  full-load hypotheses). On a regular cell ($n>=3$), @eq-press-pt gives
  an interpolation error of at most $C k_n^2 t_(n-1)^(-3/2)<=C tau^2$ (valid
  even at $alpha=3/4$), since the primitive of a constant pressure is affine.
  On the first two cells, the interpolation error is bounded directly by
  $2 sqrt(delta) norm(p)_(L^2 (0,t_2;Q))<=C tau^2$. Applying
  @eq-press-cumulative at the nodes and subtracting any two values of the
  primitive yields @eq-press-primitive, and integration by parts immediately
  implies @eq-press-negative.

  We note that @eq-press-negative can also be deduced without @eq-press-pt:
  for any $v in H_0^1 (0,T;Q)$, setting $v_n=I_n v$ and $v_(N+1)=0$ allows
  summation by parts,
  $
    sum_n k_n (overline(p)_n-P^n,v_n)
    =sum_n (cal(P)_(0,n),v_n-v_(n+1)),
  $
  where $sum_n norm(v_n-v_(n+1))<=2 integral_0^T norm(v') dif t$ (using
  $v(T)=0$), which combines with @eq-press-cumulative. On each cell $J_n$, the
  remaining oscillation pairing $(p-I_n p,v-v_n)$ is bounded by two
  applications of the one-dimensional Poincaré inequality as
  $C k_n^2 norm(p')_(L^2 (J_n;Q)) norm(v')_(L^2 (J_n;Q))$ for $n>=3$ (using
  $k_n^2<=C tau^2 t$) and by
  $C delta norm(p)_(L^2 (0,t_2;Q)) norm(v')_(L^2 (0,t_2;Q))$ on $(0,t_2)$;
  Cauchy–Schwarz then recovers @eq-press-negative.

  *Step 3 (Weighted $L^2$ error and point samples).* Bounding the weight
  $sigma^(1-alpha)$ by its cell maximum and using cellwise orthogonality of
  $p-I_n p$ and $overline(p)_n-P^n$, one application of the Poincaré inequality
  together with $k_n sigma(t)^(1-alpha)<=C tau t$ on regular cells and
  $sigma(t)^(1-alpha)<=C tau$ at startup reduces the first term of
  @eq-press-weight to @eq-press-mean. The same argument covers the point
  samples $p(c_n)$, since
  $sqrt(k_n) norm(p(c_n)-I_n p)<=k_n norm(p')_(L^2 (J_n;Q))$ for $n>=3$, while
  on the first two cells $c_n>=delta/2$ gives $sqrt(delta) norm(p(c_n))<=C$ and
  $sqrt(delta) norm(I_n p)<=norm(p)_(L^2 (J_n;Q))$.
]

The initial-layer weight $sigma^(1-alpha)$ in @eq-press-weight cannot be
removed in general over the force class @eq-force-class. On the unit square,
take $u=0$, $p(t)=t^(-1/2)(1+ln(T/t))^(-r)(x-1/2)$ with $r>1/2$, and
$f=nabla p$. This load belongs to @eq-force-class, and both mixed pairs
reproduce every interval mean $I_n p$ exactly. Writing $L=1+ln(T/delta)$,
however, we find $integral_0^delta norm(p(t))^2 dif t asymp L^(1-2r)$ whereas
$delta norm(I_1 p)^2<=C L^(-2r)$, so even the best piecewise-constant
approximation in time decays slower than any positive algebraic power of $tau$
in the unweighted $L^2 (0,T;Q)$ norm.

= Numerical experiments <sec-numerics>

We test the scheme on the unit square $Omega=(0,1)^2$ with final time $T=1$.
Starting with the homogeneous problem, we examine temporal convergence rates
and the effect of mesh grading on fixed meshes, spatial differences at positive
times, the discrete energy dissipation identity, independent space–time
refinement, and the strong-stability and numerical-history diagnostics; we then
probe the initial-load criterion with an unbounded $H_0^1$ velocity and test
the singular-forcing, dual-load, and mixed-pressure behavior against the
analytical estimates.

== Spatial discretization and a nonsmooth initial velocity

We divide a uniform $m times m$ grid ($m>=2$, $ell=1/m$) along
southwest–northeast diagonals. For the pointwise divergence-free
Scott–Vogelius pair $P_2$–$P_1^"disc"$ @ArnoldQin1992 we split each triangle
into three by joining its barycenter to its vertices. This is the case
$k=d=2$ of the Alfeld refinement result in Corollary 6.2 of @GuzmanNeilan2018.
For the weakly divergence-free Taylor–Hood pair $P_2$–$P_1$ we use the
triangulation before the Alfeld split. The construction in @sec-space
covers its two corner triangles with three boundary vertices. Both pairs enforce
homogeneous Dirichlet boundary conditions on the velocity and zero spatial mean
on the pressure. In both settings,
$h=max_(K in cal(T)_h) "diam"(K)=sqrt(2)/m$, since the Alfeld split preserves
the longest original edges. Throughout the experiments we assemble the
skew-symmetric form @eq-trilinear and initialize with the discrete $L^2$
projection $bold(v)_h^0=bb(P)_h bold(v)^0$ and $S_h^0=1$.

As a nonsmooth initial velocity, we take $beta=7/4$ and set
$
  f(x)=[x(1-x)]^beta, quad psi(x, y)=f(x)f(y), quad
  bold(v)^0 (x,y)=mat(f(x)f'(y); -f'(x)f(y)),
$ <eq-numerical-initial>
where $f'(x)=beta[x(1-x)]^(beta-1) (1-2x)$. This field belongs to
$dot(bold(X)) inter L^infinity (Omega)^2$ but not to $H^2 (Omega)^2$: $f$ and
$f'$ are continuous, bounded, and vanish at both endpoints, and $f''(x)$ has
leading singularities proportional to $x^(-1/4)$ and $(1-x)^(-1/4)$ that are
square-integrable, so $f in H^2 (0,1)$ and $bold(v)^0 in dot(bold(X))$.
However, $f'''(x)$ behaves like $x^(-5/4)$ near $x=0$, so
$partial_(x x) v_2^0=-f'''(x)f(y)$ fails to be square-integrable on the strip
$1/4<y<3/4$.

Unless stated otherwise, we use the explicit graded mesh @eq-explicit-grid with
$kappa=5$ ($alpha=4/5$), where $N$ counts all steps including the two
Euler–SAV startup steps and $tau$ denotes the actual largest step size. For
runs terminating at an earlier time $t_*<1$, we rescale the time grid to $t_*$
while retaining $S_h (t)=exp(-t)$.

For the Scott–Vogelius (SV) pair on an Alfeld split of the simply connected
unit square, the exact discrete Stokes complex (see the final section of
@ArnoldQin1992 and Section 4.2, eqs. (4.12)–(4.13) of @JLMNR2017; for the HCT
finite element itself see @Ciarlet2002) permits exact elimination of the
pressure: the rotated gradients of clamped $C^1$ piecewise cubic
Hsieh–Clough–Tocher (HCT) streamfunctions span $dot(bold(X))_h$ exactly.
Any velocity in $dot(bold(X))_h$ is continuous, piecewise quadratic,
and pointwise divergence-free with zero boundary trace on the simply connected
square, so integrating its components yields a $C^1$ piecewise cubic
streamfunction on each Alfeld subtriangle whose gradient vanishes on
$partial Omega$ and which can therefore be normalized to zero on the connected
boundary; conversely, the rotated gradient of every clamped HCT function lies
in $dot(bold(X))_h$. Letting $Z$ map the HCT degrees of freedom to the
quadratic velocity basis coefficients, we reduce the momentum system to
$Z^("T") M Z$, $Z^("T") K Z$, and $Z^("T") g$ (where $M,K,g$ are the velocity
mass, stiffness, and convection arrays), allowing both Stokes solves within a
step to share a single Cholesky factorization. A direct cross-check against the
mixed saddle-point solve at $m=64$, $kappa=5$, $N=4$, $q=8$ yielded a maximum
$L^2$ velocity discrepancy below $3 times 10^(-14)$ across the five aligned
trial nodes (including the initial node).

== Error definitions and reference validation

On each fixed finite element space, we compute a temporal reference trajectory
$bold(v)_"ref"$ using the same spatial matrices, convective form, quadrature
rules, and initial projection, subdividing every trial step into $q$ equal
subintervals (beginning at $q=8$ and doubling $q$ successively) while applying
the same two-step startup on the refined grid. Because every trial node is a
node of the reference grid, no temporal interpolation is needed. We monitor the
final-time and maximum nodal errors
$
  E_v^T=norm(bold(v)_h^N-bold(v)_"ref" (T)), quad
  E_v^"max"=max_(0<=n<=N) norm(bold(v)_h^n-bold(v)_"ref" (t_n)),
$ <eq-numerical-time-errors>
$
  E_S^"max"=max_(0<=n<=N) abs(e_S^n)
  =max_(0<=n<=N) abs(S_h^n-exp(-t_n/T)),
$ <eq-numerical-scalar-error>
comparing the auxiliary scalar against its exact value, and compute empirical
convergence orders from the actual largest step sizes via
$
  q_E=ln(E_"coarse"/E_"fine") /
  ln(tau_"coarse"/tau_"fine").
$ <eq-numerical-rate>

To ensure that reference errors do not contaminate the measured rates, we
require for each element pair, spatial mesh, and grading exponent that the last
two successive reference changes remain below $5%$ of the smallest nonzero error
in that study, checked separately for $E_v^T$ and $E_v^"max"$.

For piecewise quadratic velocities, degree-6 triangle quadrature integrates all
bilinear and trilinear forms exactly; for the nonpolynomial initial velocity
@eq-numerical-initial we use a degree-12 quadrature rule. At $m=32,64$, raising
this initial quadrature degree to 24 changes $bold(v)_h^0$ by at most
$1.43 times 10^(-8)$ for Taylor–Hood (TH) and $1.64 times 10^(-9)$ for SV,
while at $N=32$ one extra step of iterative refinement in the mixed linear
solves changes the velocity by less than $1.2 times 10^(-13)$. Each temporal
study initializes the trial and reference trajectories from the same computed
projection. As an additional sensitivity check, perturbing the trial and
reference runs jointly for TH at $N=256$ and $m=32,64$ (with $q=8$ fixed) by
raising the initial quadrature degree from 12 to 24 changed the velocity error
field by at most $6.56 times 10^(-12)$ over all sampled nodes. Adding two
iterative corrections reduced the final-time error on $m=64$ from
$1.03 times 10^(-14)$ to $1.22 times 10^(-18)$. The maximum nodal errors
in both runs round to $7.921 times 10^(-7)$. Raising the quadrature degree for the
discrete forms from 6 to 10 at $m=16$, $N=8$, $q=32$ altered the sampled error
fields by less than $9.2 times 10^(-15)$ for both pairs.

== Temporal order and the effect of grading

#let temporal = data("temporal")
#let study = temporal.filter(r => r.kappa == "5")
#result-table(
  ([Pair], [$m$], [$N$], [$tau$], [$q$], [$E_v^T$], [$E_v^"max"$], [$q_v$], [$E_S^"max"$], [$q_S$]),
  study.map(r => (r.pair,r.m,r.N,dec(r.tau,digits:5),r.q,sci(r.Ev_final),
    sci(r.Ev_max),dec(r.order_v,digits:3),sci(r.Es_max),dec(r.order_s,digits:3))),
  [Temporal refinement at $kappa=5$. The reported convergence orders are based
    on the maximum nodal errors, with $q$ reference substeps per trial interval.],
) <tab-numerical-time>

@tab-numerical-time summarizes temporal refinement at $kappa=5$. On the finest
refinement for $m=32$ and $m=64$, the observed velocity orders are $2.0230$ for
TH and $2.0241$ for SV, while the scalar order is $2.0222$ in all four cases.
Because the homogeneous velocity decays rapidly by $T=1$, $E_v^T$ at $N=256$
approaches floating-point roundoff and becomes sensitive to solver tolerances;
$E_v^"max"$, which captures the initial layer directly, provides the clean
observable for comparing temporal convergence across meshes.

#let fits = data("grading_fits")
#result-table(
  ([Pair], [$kappa$], [$tau$], [$E_v^"max"$], [Fitted $q_v$], [$E_S^"max"$]),
  fits.map(r => (r.pair,r.kappa,dec(r.tau,digits:6),sci(r.Ev_max),
    dec(r.fitted_order_v),sci(r.Es_max))),
  [Effect of the grading parameter $kappa$ at $m=32$. Errors are reported at
    $N=256$, and least-squares slopes are fitted over $N=32,64,128,256$.],
) <tab-numerical-grading>

#figure(image("GradedCNSAV/results/grading.png", width: 100%),
  caption: [Maximum nodal velocity errors at $m=32$ for TH (left) and SV (right),
    compared against dashed reference lines of slope two.],
) <fig-numerical-grading>

The grading comparison in @tab-numerical-grading and @fig-numerical-grading
illustrates the need for temporal refinement near $t=0$: the uniform grid
($kappa=1$) suffers clear order reduction, whereas the graded grids recover
second-order accuracy. At the critical exponent $kappa=4$ ($alpha=3/4$), SV
achieves a fitted order of $2.0372$ and a finest-pair order of $2.0174$, in
agreement with @thm-original. Although $kappa=3$ also behaves smoothly on this
fixed mesh $m=32$, our mesh-independent convergence proof requires $kappa>=4$
as in @eq-alpha.

== Spatial differences at positive times

A preliminary TH experiment at $t=1/4$ and $t=1$ (with $m=64$ compared against
$m_"ref"=128$; see @tab-numerical-screen) illustrates why isolating spatial
discretization errors at late times is delicate here: doubling $N$ from 32 to
64 changed the reference velocity by $1.18 times 10^(-7)$ at $t=1/4$ and
$3.37 times 10^(-7)$ at $t=1$, swamping the corresponding spatial differences
of $4.63 times 10^(-10)$ and $1.02 times 10^(-8)$.

#result-table(
  ([$t_*$], [$m$], [$m_"ref"$], [$N$], [Mesh difference], [Trial change], [Reference change]),
  data("spatial_screen").filter(r => r.N=="64").map(r =>
    (r.time,r.m,r.m_ref,r.N,sci(r.coarse_fine_difference),sci(r.time_change),sci(r.reference_time_change))),
  [Late-time spatial resolution screening for TH. The final two columns compare
    $N=32$ and $N=64$ on the trial and reference meshes.],
) <tab-numerical-screen>

We therefore evaluate TH spatial differences at earlier times $t_*=1/40$ and
$t_*=1/20$ across meshes $m=2,4,8,16$ (with $m=2$ serving as a coarse
baseline). At each observation time we rescale the 32-step graded grid to $t_*$
and subdivide every interval into $q$ equal substeps, giving a common time grid
with $N=32q$ steps ($32q+1$ time nodes including $t_0=0$) across all spatial
meshes (in contrast to the temporal convergence studies, where each graded grid
is generated anew). For the spatial reference
on $m=16$, we raise the Taylor–Hood polynomial degree to velocity orders
$p_"ref"=4,5,6$ (with continuous pressure of degree $p_"ref"-1$) and integrate
the discrete forms with degree-$(3p-1)$ quadrature for $p>=3$. To measure the
$L^2$ difference between two velocity fields without quadrature aliasing, we
prolong both onto a common nested mesh of matching polynomial degree and apply
its exact mass matrix.

#let spatial = data("space_2_4_8_16")
#result-table(
  ([$t_*$], [$m$], [$h$], [$N$], [$q$], [$m_"ref"$], [$p_"ref"$], [$E_x$], [$q_x$]),
  spatial.map(r => (r.t,r.m,dec(r.h,digits:5),r.N,r.q,r.mref,r.pref,sci(r.Ev),dec(r.order))),
  [Spatial $L^2$ velocity differences and convergence orders at $t_*=1/40$ and
    $t_*=1/20$ for TH, using degree-$p_"ref"$ reference solutions on $m_"ref"=16$.],
) <tab-numerical-space>

At each observation time we checked two successive doublings of $N$ on the
error fields, two successive increments of $p_"ref"$, an increase of the
initial quadrature degree from 24 to 36, and tightened linear-solver
tolerances, keeping every perturbation below $5%$ of the smallest reported
spatial difference. On the finest refinement (@tab-numerical-space), the
observed spatial orders are $3.0039$ at $t_*=1/40$ and $3.1533$ at $t_*=1/20$;
the largest time-refinement changes were $1.27 times 10^(-7)$ and
$4.26 times 10^(-8)$ (rounded up), safely below the respective $5%$ thresholds
of $1.53 times 10^(-7)$ and $4.36 times 10^(-8)$. These cubic fixed-time rates
reflect the $P_2$ approximation of a velocity regularized by parabolic
smoothing by time $t_*$; they do not improve the worst-case uniform spatial
order $O(h^2 sigma(t_n)^(-1/2))$ in @uc-total-error.

== Energy identities and independent space–time refinement

To test the discrete energy dissipation identity of @prop-energy numerically
for both pairs, we evaluate the joint energy
$E^n=norm(bold(v)_h^n)^2+abs(S_h^n)^2$ on $m=16$ for $kappa=1,5$ and
$N=4,8,16,32$. Defining the nonnegative step dissipation
$
  D_n=cases(
    norm(bold(v)_h^n-bold(v)_h^(n-1))^2+abs(S_h^n-S_h^(n-1))^2
    +2tau_n norm(bold(v)_h^n)_1^2+2tau_n abs(S_h^n)^2 & quad 1<=n<=2,
    2tau_n norm(overline(bold(v))_h^n)_1^2+2tau_n abs(overline(S)_h^n)^2 & quad n>=3,
  )
$ <eq-numerical-dissipation>
the discrete energy balance predicts $R_n=E^n-E^(n-1)+D_n=0$ in exact
arithmetic for every positive step size, so $E^n$ is monotonically
nonincreasing while the dissipation-compensated total
$E^n+sum_(j=1)^n D_j$ equals $E^0$. We record the maximum one-step defect,
cumulative defect, and maximum energy increase:
$
  eta_E=max_n abs(R_n)/E^0, quad
  eta_C=abs(E^N+sum_(n=1)^N D_n-E^0)/E^0, quad
  G_+=max_n max(0, E^n-E^(n-1))/E^0.
$ <eq-numerical-energy-check>
Note that both momentum and scalar equations use the same assembled convective
term, and the exact monotonicity applies to the joint energy $E^n$ (not
necessarily to the kinetic energy $norm(bold(v)_h^n)^2$ alone).

#result-table(
  ([Pair], [$kappa$], [$N$], [$tau$], [$eta_E$], [$eta_C$], [$G_+$]),
  data("energy").filter(r => r.N=="8").map(r =>
    (r.pair,r.kappa,r.N,dec(r.tau,digits:5),sci(r.eta_E),sci(r.eta_C),sci(r.Gplus))),
  [Modified-energy dissipation diagnostics at $m=16$ and $N=8$.],
) <tab-numerical-energy>

Across all 16 combinations of pair, $kappa in {1,5}$, and $N in {4,8,16,32}$
(illustrated at $N=8$ in @tab-numerical-energy and @fig-numerical-energy), the
largest relative one-step defect is $9.33 times 10^(-16)$, the largest
cumulative defect is $2.00 times 10^(-15)$, and $G_+=0$ on every run.

#figure(image("GradedCNSAV/results/energy.png", width: 100%),
  caption: [Evolution of the normalized joint energy $E^n/E^0$. Adding the
    accumulated dissipation restores the horizontal reference line at unity.],
) <fig-numerical-energy>

Next, we examine the behavior of the temporal error under independent spatial
and temporal refinement by fixing $kappa=5$ and running all 30 combinations of
element pair, $m=16,32,64$, and $N=4,8,16,32,64$, comparing each trajectory
against a temporal reference on the same spatial mesh
(@tab-numerical-coupling). For all six spatial discretizations, $E_v^"max"$ increases by
$26.58%$–$26.75%$ from $N=4$ to $N=8$ in the pre-asymptotic regime before
decreasing monotonically on subsequent refinements. At each fixed $N$ in this
sweep, the relative spread
$(max E_v^"max"-min E_v^"max")/(min E_v^"max")$ across all six spatial
discretizations remains small, peaking at $0.3544%$ (below $0.355%$) at $N=16$
and staying below $0.101%$ at $N=4,8,32,64$. These 30 finite runs illustrate
the mesh-insensitive behavior over the tested range; the absence of a $tau$–$h$
coupling is established analytically by @thm-original.

#let sweep = data("coupling")
#let history = data("history")
#result-table(
  ([Pair], [$m$], ..(4,8,16,32,64).map(n => [$N=#n$])),
  ("TH","SV").map(pair => (16,32,64).map(m =>
    (pair,str(m),..sweep.filter(r => r.pair==pair and int(r.m)==m).map(r=>sci(r.Ev_max))))).flatten(),
  [Maximum nodal velocity errors under independent spatial and temporal refinement ($kappa=5$).],
) <tab-numerical-coupling>

== Strong-stability diagnostics

To examine @thm-main, we fix $kappa=5$, take $m=16,32,64$, and choose $N=4m$ so
that $tau asymp h$ and $delta asymp h^kappa$, which keeps $delta(1+abs(ln h))$
bounded. We evaluate
$
  M_1=max_(0<=n<=N) norm(bold(v)_h^n)_1^2, quad
  M_infinity=max_(1<=n<=N) sigma(t_n)^(1/2)norm(bold(v)_h^n)_(L^infinity)^2,
$
$
  J_t=sum_(n=1)^N tau_n norm(overline(partial)_tau bold(v)_h^n)^2, quad
  J_A=sum_(n=1)^2 tau_n norm(A_h bold(v)_h^n)^2
  +sum_(n=3)^N tau_n norm(A_h overline(bold(v))_h^n)^2.
$
Whereas $M_1$ and $M_infinity$ are uniformly bounded without a coupling between
$tau$ and $h$, uniform boundedness of $J_t$ and $J_A$ is governed by the
initial-load criterion @eq-initial-criterion. We compute sampled estimates of
the squared maximum velocity magnitude on nested barycentric lattices within
each triangle (including edges), starting from four subdivisions per edge and
doubling until two successive relative changes in the squared maximum fall
below $10^(-3)$; this stopping rule is an empirical sampling criterion rather
than a certified relative error bound for the continuous $L^infinity$ norm. To
evaluate $norm(A_h Q_n)$, we solve the constrained mass-matrix Riesz problem on
$dot(bold(X))_h$.

#result-table(
  ([Pair], [$m$], [$N$], [$tau$], [$M_1$], [$M_infinity$], [$J_t$], [$J_A$]),
  data("strong_16_32_64").map(r => (r.pair,r.m,r.N,dec(r.tau,digits:5),dec(r.M1,digits:6),
    sci(r.M_inf),dec(r.J_t,digits:7),dec(r.J_A,digits:7))),
  [Strong-stability diagnostics along $N=4m$ at $kappa=5$. The sampled
    $L^infinity$ diagnostics use nested barycentric lattices refined until two
    successive relative changes in the squared maximum fall below $10^(-3)$.],
) <tab-numerical-strong>

As shown in @tab-numerical-strong, all four diagnostics stabilize smoothly
under refinement. For this relatively small initial velocity, the independently
computed sums $J_t$ and $J_A$ closely track one another, reflecting near-Stokes
balance in the momentum equation.

== Numerical-history diagnostics

For the same runs we record $Lambda_h$ from @hist-history, a sampled
version $hat(Gamma)_h^"samp"$ of @hist-full-Gamma, and $I_h=delta norm(G_1)^2$.
For each predictor $Y_n$, including $Y_1=bold(v)_h^0$ and $Y_2=bold(v)_h^1$,
let $m_n$ be the maximum of $abs(Y_n)$ on the final sampling lattice chosen
by the refinement rule in @tab-numerical-strong. We compute
#unnum[
  $ hat(Gamma)_h^"samp"=sum_(n=1)^N tau_n (m_n+norm(nabla Y_n)_(L^4))^2. $
]
The quadrature is exact for the piecewise quartic $abs(nabla Y_n)^4$.
For the same discrete fields in exact arithmetic,
$m_n<=norm(Y_n)_(L^infinity)$ implies $hat(Gamma)_h^"samp"<=hat(Gamma)_h$.
We obtain $G_1$ by a
constrained mass solve on $dot(bold(X))_h$ once the initial projection is fixed.

#result-table(
  ([Pair], [$m$], [$N$], [$Lambda_h$], [$hat(Gamma)_h^"samp"$], [$I_h$]),
  history.filter(r => int(r.N)==4*int(r.m)).map(r =>
    (r.pair,r.m,r.N,sci(r.Lambda_h),sci(r.Gamma_hat_h),sci(r.delta_G1_sq))),
  [History diagnostics and weighted initial load for the runs in
    @tab-numerical-strong. The predictor maxima are sampled.],
) <tab-numerical-history>

Across all 34 distinct runs formed by combining the 30 independent-refinement
cases of @tab-numerical-coupling with the six diagonal runs of
@tab-numerical-history (which share two cases), the observed values satisfy
$Lambda_h<=1.261 times 10^(-4)$, $hat(Gamma)_h^"samp"<=6.790 times 10^(-3)$,
and $I_h<=5.202 times 10^(-9)$. The sampled values do not certify an
upper bound on the exact history sum. For sufficiently small $tau$ independent of $h$,
@thm-original bounds $Lambda_h$ uniformly and @thm-main characterizes
uniform boundedness of $cal(S)_N$ through $I_h$. A uniform bound on
$hat(Gamma)_h$ is sufficient for strong stability by @prop-history-strong.

Consider now the exact $L^2$ projection of the bounded initial velocity
@eq-numerical-initial. Since $f''(x) asymp x^(-1/4)$ as $x arrow 0^+$,
$partial_x v_2^0=-f''(x)f(y)$ fails to belong to $L^4$ on the strip
$1/4<y<3/4$. Yet $bb(P)_h bold(v)^0$ converges to $bold(v)^0$ in $L^2$ by
best approximation and @eq-fortin-approx. If the projected gradients
had a bounded subsequence in $L^4$, Poincaré's inequality and weak
compactness would give a subsequential weak limit in $W^(1,4) (Omega)^2$.
The $L^2$ limit identifies it with $bold(v)^0$, a contradiction. Thus on
any fixed time grid with $delta>0$,
$hat(Gamma)_h>=delta norm(nabla bb(P)_h bold(v)^0)_(L^4)^2 arrow infinity$
as $h arrow 0$. This divergence does not imply that $cal(S)_N$ diverges.
In the computations with $N=4$, $hat(Gamma)_h^"samp"$ increases for both
pairs as $m$ runs through $16,32,64$.

== A solenoidal initial velocity unbounded at one point

We use the fixed datum @eq-rough-datum of @thm-rough with center
$(1/2,1/2)$ and radius $R=3/8$. In the coordinates used for quadrature,
$r^2=(x-1/2)^2+(y-1/2)^2$ and
$psi=(y-1/2)exp(-r^2/(R^2-r^2))(1+ln(R/r))^(1/3)$ inside the punctured disk.

Fixing $N=12$ and $kappa=5$ (giving startup step $delta=1/244$), we refine the
spatial mesh from $m=4$ to $m=32$ and report $norm(bb(P)_h u_0)_1$, the sampled
$L^infinity$ norm, $norm(G_1)$, $I_h$, and the full strong sum $cal(S)_N$
(including the scalar difference-quotient term) in @tab-rough.

#let rough = data("rough_initial")
#result-table(
  ([Pair], [$m$], [$norm(bb(P)_h u_0)_1$], [$norm(bb(P)_h u_0)_(L^infinity)$],
   [$norm(G_1)$], [$I_h$], [$cal(S)_N$]),
  rough.filter(r=>r.initial_degree=="48").map(r =>
    (r.pair,r.m,dec(r.u0_h1),dec(r.u0_linf_sample),dec(r.G1_l2),sci(r.delta_G1_sq),dec(r.strong_sum))),
  [Initial-load diagnostics for the unbounded velocity $u_0 in dot(bold(X))$ at
    $N=12$, $kappa=5$, computed with degree-48 initial quadrature. The
    $L^infinity$ column reports the maximum velocity magnitude sampled on
    nested barycentric lattices.],
) <tab-rough>

Raising the initial quadrature degree from 24 to 48 shifts $I_h$ by less than
$0.054%$ and $cal(S)_N$ by less than $0.009%$, while the relative residual of
the first momentum equation remains below $1.43 times 10^(-11)$. In
@tab-rough, $norm(G_1)$ decreases at every refinement for TH. For SV it
increases from $m=4$ to $m=8$ and then decreases on both finer meshes.
These four meshes do not exhibit the asymptotic growth in @eq-rough-order.
That two-sided estimate concerns the exact projection as $h arrow 0$ and
implies no monotonicity. The norm itself grows only as the sixth root
of $ln(1/h)$. The quadrature comparison measures sensitivity on the
reported meshes. We
do not assume that $N=12$ meets the small-step threshold in @thm-main.

== Singular external forcing with a spatial jump

To illustrate @thm-forced, we combine the initial datum @eq-numerical-initial
(projected with degree-24 quadrature) on $m=4$ and $kappa=5$ with the singular
body force
$
  f(t,x,y)=t^(-1/4) g(x,y), quad
  g(x,y)=bold(1)_(y<1/2) (1,1)^("T").
$
The discontinuity lies along element edges and jumps in both normal and
tangential components, so $g$ is neither solenoidal nor irrotational, while
$t^(-1/4)$ falls inside @eq-force-class. We average the singular factor
analytically over every interval $(a,b]$ (including all reference substeps) as
$(4(b^(3/4)-a^(3/4)))/(3(b-a))$, apply the same reference-convergence criteria as
in the homogeneous study, and subtract the discrete external work
$2tau_n (F_n,Q_n)$ from each step residual in @eq-numerical-energy-check so
that the work-corrected energy balance reads
$
  E^N+sum_(n=1)^N D_n-sum_(n=1)^N 2tau_n (F_n,Q_n)=E^0.
$

#let singular = data("singular_TH") + data("singular_SV")
#result-table(
  ([Pair], [$N$], [$q$], [$E_v^"max"$], [Order], [$E_S^"max"$], [Order], [$eta_E$]),
  singular.map(r => (r.pair,r.N,r.q,sci(r.Ev_max),dec(r.order_v),
    sci(r.Es_max),dec(r.order_s),sci(r.eta_E))),
  [Maximum nodal errors and work-corrected energy residuals for the singular
    forcing $f(t)=t^(-1/4) g$ ($m=4$, $kappa=5$).],
) <tab-singular>

@tab-singular shows second-order convergence in both velocity and scalar: on
the finest refinement, the velocity orders are $2.0235$ for TH and $2.0231$ for
SV, both scalar orders are $2.0222$, and the cumulative work-corrected energy
balance defect stays below $6.84 times 10^(-15)$ across all eight runs.

== An exact solution for a dual load

To test @prop-force-trajectory and the exact strong identity
@eq-effective-load directly against an analytical solution, let
$p(s)=(1-abs(s-1))_+$ and define the $C^1$ streamfunction and velocity
$
  psi(x,y)=integral_0^1 p(3x-r)p(3y-r) dif r, quad
  z=(partial_y psi,-partial_x psi).
$
Differentiating the piecewise linear factors under the integral shows that $psi$
is $C^1$ on $RR^2$ and piecewise cubic across the lines where $3x$, $3y$, or
$3(x-y)$ is an integer, with support contained in $[0,1]^2$. In particular,
both $psi$ and its first derivatives vanish on $partial Omega$; hence $z$ is
continuous piecewise quadratic, pointwise divergence-free, has zero trace on
$partial Omega$, and aligns with the edges of the $m=6$ SW–NE triangulation
(and its Alfeld split and nested refinements), so $z$ belongs to both discrete
kernels on $m=6$ and on all nested refinements. Setting $a(t)=t^(5/4)$ and prescribing the weak load
$
  lr(⟨f(t),v⟩)=a'(t)(z,v)+a(t)(nabla z,nabla v)+a(t)^2 b(z,z,v)
$
includes the distributional jumps of the normal derivative of $z$ in the
diffusive functional, making $u(t)=U(t)=a(t)z$ (with $p=0$ and $bold(v)^0=0$)
the exact continuous and Galerkin solution. Near $t=0$, the weighted
second-derivative integrand in @eq-force-trajectory behaves like $t^(3/2)$, and
all three powers of $t$ in the load are integrated analytically on each step.

On $m=6$, exact integration gives $norm(z)^2=19/15$ and $norm(z)_1^2=99$, so
the exact work in the joint energy convention is
$W=2 integral_0^1 lr(⟨f(t),a(t)z⟩) dif t=19/15+396/7$, which we compare against
the discrete work $W_h=2 sum_n tau_n (F_n,Q_n)$.

#result-table(
  ([Pair], [$N$], [$E_v^"max"$], [Order], [$E_S^"max"$], [Order], [$abs(W_h-W)$], [$eta_E$]),
  data("forced_study").map(r => (r.pair,r.N,sci(r.Ev_max),dec(r.order_v),
    sci(r.Es_max),dec(r.order_s),sci(r.work_error),sci(r.eta_E))),
  [Maximum nodal errors against the exact dual-load solution, discrete work
    errors, and work-corrected energy residuals ($m=6$, $kappa=5$).],
) <tab-forced>

Both pairs achieve finest-level velocity orders rounding to $2.0223$
(@tab-forced). On the finest grid the initial and final joint energies are
$E^0=1$ and $E^N approx 1.402$, respectively. The work-corrected energy
balance defect remains below $3 times 10^(-13)$ across all ten runs. We also
checked @eq-effective-load on every prefix ($992$ prefixes in total) by
assembling @eq-trilinear with its divergence correction and solving separate
constrained mass systems for the effective load and $A_h Q_n$: both two-sided
inequalities hold throughout, and the identity residual normalized by
$1+cal(W)_m$ is below $2.06 times 10^(-14)$.

== Pressure with a singular gradient force

We perform two mixed-pressure experiments at $T=1$ and $kappa=5$. First, we
keep the exact velocity of @tab-forced on $m=6$ and add the singular gradient
load $nabla p$ with $p(t,x,y)=t^(-1/4)(x-2y+1/2)$. Because this affine pressure
lies in both pressure spaces, the velocity and pressure have no spatial
approximation error, so $(U,p)$ is the exact mixed Galerkin solution (with
$t^(-1/4)$ integrated analytically on each step). We measure the step-weighted
discrete $L^2$-in-time interval-mean error, the maximum nodal primitive error,
and the maximum off-grid midpoint primitive error (with $c_n=(t_(n-1)+t_n)/2$):
$
  E_p=norm(overline(p)-P)_k, quad E_I=max_(1<=j<=N) norm(cal(P)_(0,j)), \
  E_M=max_(1<=n<=N) norm(integral_0^(c_n) (p(r)-P_(h,tau)(r)) dif r).
$
Note that the combined load here contains the distributional normal-derivative
jumps of $z$ and therefore belongs to $L^1 (0,T;bold(X)')$ rather than
$L^2 (0,T;L^2 (Omega)^2)$, so @thm-forced and the general full-load estimate
@eq-press-primitive do not apply directly. Instead, $U$ satisfies
@prop-force-trajectory, so @eq-press-temporal gives $E_I<=C tau^2$ and
@eq-press-fixed gives the fixed-mesh bound $E_p<=C h^(-1) tau^2$ (improving to
$C h^(-1/2) tau^2$ under the convex-domain $H^2$ Neumann regularity estimate
and $epsilon_h<=C h$, which holds here since $epsilon_h=0$ for SV and
$epsilon_h<=C h$ for the continuous piecewise-linear TH pressure space). For the off-grid error $E_M$,
comparing the piecewise-affine discrete primitive with the piecewise-linear
nodal interpolant of the explicit exact primitive
$Phi(t,x,y)=4/3 t^(3/4)(x-2y+1/2)$ bounds $E_M$ by $E_I$ plus the linear
interpolation error of $4/3 t^(3/4)$: on the two startup cells $[0,2delta]$,
monotonicity yields an interpolation error of $O(delta^(3/4))=O(tau^(15/4))$
for $kappa=5$ ($alpha=4/5$), while on each regular cell $[t_(n-1),t_n]$
($n>=3$), the second derivative $-1/4 t^(-5/4)$ yields
$O(k_n^2 t_(n-1)^(-5/4))=O(tau^2 t_(n-1)^(2alpha-5/4))=O(tau^2 t_(n-1)^(7/20))=O(tau^2)$.
Thus $E_M=O(tau^2)$ holds for this example on $m=6$. Second, to isolate spatial
pressure approximation and pressure-robustness in a setting covered directly by
@thm-forced and @thm-press-window–@thm-press-time, we take $u=0$,
$p=t^(-1/4)(x^2 y-1/6)$, and $f=nabla p$ with $N=16$ fixed and refine $m$.

#let pressure-data = data("pressure")
#let pressure-table(study,header,caption) = result-table(
  ([Pair], header, [$E_p$], [Order], [$E_I$], [Order], [$E_M$], [Order], [$E_v^"max"$]),
  pressure-data.filter(r=>r.study==study).map(r=>(
    r.pair,if study=="time" { r.N } else { r.m },sci(r.mean_error),dec(r.mean_order),
    sci(r.primitive_error),dec(r.primitive_order),sci(r.mid_error),dec(r.mid_order),sci(r.max_velocity_error))),
  caption)
#pressure-table("time",[$N$],[Temporal pressure errors on $m=6$ for the exact nonzero velocity with singular affine pressure.]) <tab-pressure-time>

In the temporal study (@tab-pressure-time), the finest-level orders for $E_p$
and $E_I$ round to $2.0213$ and $2.0215$ for both pairs, and the off-grid
primitive order is $1.9837$, illustrating @eq-press-temporal, @eq-press-fixed,
and the explicit off-grid primitive bound above. As noted after @thm-press-mean,
this fixed-mesh experiment illustrates fixed-space second-order temporal
convergence rather than a mesh-independent $O(tau^2)$ bound for $E_p$.

#pressure-table("space",[$m$],[Spatial pressure errors and spurious velocity response to a pure gradient force ($N=16$).]) <tab-pressure-space>

In the spatial study (@tab-pressure-space), the cubic potential lies outside
both pressure spaces, and on the finest mesh the spatial convergence orders for
$E_p$ and $E_I$ approach two. At fixed $N=16$, refining the spatial mesh
leaves the interpolation error of the exact pressure primitive unchanged.
The midpoint error $E_M$ includes this contribution, and its observed order
on the last refinement falls to $1.4141$ (TH) and $0.6786$ (SV). The
contrast in $E_v^"max"$ reflects pressure-robustness @JLMNR2017: for SV, every
discrete solenoidal test function annihilates the gradient load so the discrete
velocity stays at roundoff (at most $1.721 times 10^(-15)$, attained at $m=8$),
whereas for TH the spurious velocity decays from $1.39 times 10^(-4)$ to
$9.40 times 10^(-7)$ under mesh refinement. Across both pressure studies, the
largest absolute spatial mean of any recovered pressure is below
$2.27 times 10^(-13)$.

= Conclusions <sec-conclusions>

The graded Crank–Nicolson–SAV finite element scheme developed here combines
explicit extrapolation of both convective factors, two Rannacher-type backward
Euler–SAV startup steps, and a prescribed exponential auxiliary variable. At
each step, scalar elimination yields two linear mixed Stokes solves sharing the
same velocity-independent symmetric saddle-point matrix, whose reduction to the
discrete solenoidal kernel is the symmetric positive definite operator
$L_n=I+theta_n tau_n A_h$ (reusable across steps whenever $theta_n tau_n$ is
unchanged). The discretization is
uniquely solvable and satisfies exact modified-energy dissipation identities
for arbitrary positive step sizes. Under the grading assumptions
@eq-alpha–@eq-grading, sufficiently small $tau$ independent of $h$ yields
uniform nodal $H^1$ stability and the mesh-uncoupled total $L^2$ velocity bound
$C(tau^2 sigma(t_n)^(2alpha-3/2)+h^2 sigma(t_n)^(-1/2))$ for $3/4<alpha<1$ in
both weakly and pointwise divergence-free conforming mixed spaces, and down to
the critical endpoint $alpha=3/4$ for pointwise divergence-free pairs.

Averaging the semidiscrete equations over each time step removes third time
derivatives from the consistency analysis and produces localized residual
budgets compatible with the $H_0^1$ initial layer. Summing the resulting
localized midpoint dissipation over dyadic time blocks bounds the post-layer
midpoint tail in $H^1$ by $C tau s^(alpha-1)$, separating each alternating
nodal error into an initial-layer mode small in $L^2$ and a post-layer tail
small in $H^1$ so that the weakly divergence-free quadratic convection term
closes without a $tau$–$h$ coupling. Applying the same splitting across dyadic
Stokes spectral bands establishes a mesh-independent $L^infinity$ bound on the
temporal error, while identifying the weighted initial convective load $I_h$ as
the exact necessary and sufficient obstruction governing uniform boundedness of
the full discrete Stokes and time-difference sum $cal(S)_N$. For the fixed
datum @eq-rough-datum, solenoidal tests on disjoint annuli and a
mesh-scale comparison give $cal(S)_N asymp 1+delta (ln(1/h))^(1/3)$.
The worst-case order on the solenoidal unit energy ball is
$1+delta ln(1/h)$. Boundedness of $delta ln(1/h)$ is necessary even
when each fixed datum in the ball is allowed its own stability constant.

With interval-averaged forcing on the half-open intervals $J_n=(t_(n-1),t_n]$,
energy stability extends to finite $L^2$-valued measures and impulses at
arbitrary positive times (including grid nodes), while the convergence,
$L^infinity$, and initial-load bounds extend to the weighted force class
@eq-force-class covering singular loads such as $t^(-q) g$ ($0<q<1/2$). Mixed
pressure recovery over the full velocity space is uniquely defined for
arbitrary positive step sizes and weak or measure-valued loads; under the
full-load convergence hypotheses of @thm-original or @thm-forced and
first-order pressure approximation, the time-integrated primitive error is
$O(h+tau^2)$ uniformly over arbitrary time intervals, and under convex-domain
$H^2$ Neumann regularity together with $norm(A)_k<=C h$ and
$epsilon_h<=C sqrt(h)$ (with $epsilon_h=0$ in the pointwise divergence-free
case), a boundary-trace transfer yields the step-weighted discrete $L^2$-in-time
interval-mean bound $norm(overline(p)-P)_k<=C(sqrt(h)+tau)$, independently of
$I_h$. The
Taylor–Hood and Scott–Vogelius computations in @sec-numerics illustrate these
convergence rates, energy dissipation balances, strong-stability diagnostics,
and pressure-robustness contrasts.

*Scope of the accompanying Lean formalization.* Alongside the Julia numerical
package, the core algebraic, stability, and temporal-error arguments have been
machine-checked in Lean 4, where the scalar damping parameter $gamma>0$ is kept
general (specialized to $gamma=1/T$ here) and the $N-2$ Crank–Nicolson steps
are indexed separately from the two startup steps. For the homogeneous problem,
`CNSAV.main_on_graded_mixed_mesh` uses the two-sided grading, startup,
step-ratio and node comparability assumptions of @sec-scheme.
`CNSAV.main_on_explicit_mixed_mesh` specializes the result to @eq-explicit-grid.
Both theorems assume $tau<=tau_0$ with $tau_0$ independent of $h$ for fixed
mesh and approximation constants. At $alpha=3/4$ they require pointwise
divergence freedom. They construct a semidiscrete Galerkin trajectory
and a fully discrete velocity–scalar pair and prove uniqueness of the pair
at every grid node. The separate theorem
`CNSAV.global_semidiscrete_trajectory` proves uniqueness of the semidiscrete
ODE evolution.

For every prefix ending at $t_m$, the two main theorems bound the joint
squared error and accumulated dissipation by
$C tau^4 sigma(t_m)^(4alpha-3)$ as in @uc-local-error. They also give
uniform nodal $H^1$ stability, a bound on $Lambda_h$, the weak time-difference
estimate @uc-time-stability, the maximum-norm bounds @eq-main-nodes and
$c I_h<=cal(S)_N<=C(1+I_h)$. The theorem
`CNSAV.Rough.graded_strong_bounds` uses the terminal scalar estimate to
strengthen the lower bound to $c(1+I_h)$ as in @eq-initial-criterion.
The proofs use the averaged residuals,
a grid-node version of @eq-midpoint-tail obtained by weighted Cauchy–Schwarz
and summation by parts, and a spectral decomposition of the discrete Stokes
operator. The endpoint $alpha=3/4$ uses the integrated curvature bound and
the diagonal convection estimate for pointwise divergence-free velocities.
The total error estimate @uc-total-error uses the additional spatial
comparison hypotheses in `SpatialEvolutionData`.

For @thm-rough, the `CNSAV.Rough` proofs differentiate the actual radial
profile, bound its gradient integral and the center boundary term, and
compute the polar moments of the test streams. They prove the nonzero
rescaled limit in `moment_limit`, transfer the pairings through the
mass projection in `pairing_error` and apply Bessel's inequality in
`log_lower`. Theorems `fixed_grid_failure` and `joint_failure` prove divergence
for the respective refinement families. The physical Sobolev realization,
the Cartesian-to-polar identities for the integrals, orthogonality from
disjoint supports, and the spatial estimates for the form and approximants
are analytic inputs in `Annuli` and `Approximation`. The theorem
`graded_separation` invokes `main_on_graded_mixed_mesh` to obtain the
trajectory and the first scalar rate bound used by `Computed`. It proves
the nodal bounds and the strong-sum lower bound for that same trajectory.

For the matching upper bound, `cap_energy` proves integrability and
bounds the three radial integrals for the capped profile. The transfer through the unmodified
initial projection gives `sharp_fixed_load` and `sharp_fixed_strong`.
`stokes_approximant` derives the smooth approximation property from the
mixed Stokes estimates given a load realizing the prescribed velocity.
The bounds relating the Cartesian norms and the comparison load to
the radial integrals enter through `CapRealization`.
`ProductTests` supplies the diagonal identity and mixed product estimate. The corresponding product
uses $(a dot nabla)b+1/2(nabla dot b)a$, whose diagonal includes the
weak-divergence correction in @eq-trilinear.

For @thm-ball, `band_gradient_bound` controls the radial energy uniformly
in the dilation parameter. Given its identification with the physical
gradient integral, `sharp_ball_lower` uses this bound, the annular
moments and a block of orthogonal tests. The spectral estimate gives
`sharp_ball_upper`. Given the load and strong-sum comparisons,
`ball_strong_order` and `strong_mesh_criterion` prove the supremum
estimate and the three equivalent boundedness properties.
`fixed_datum_little_o` formalizes the density argument. The physical
realization of the velocity family, the dense regular class and the
spatial estimates on that class and on the bilinear map are supplied
by the analysis in @sec-ball.

The earlier theorem `CNSAV.main_from_finite_element_assumptions` takes both
trajectories as inputs and assumes $alpha>3/4$ and $tau^2<=c h^chi$.
Under `FiniteElementAssumptions` it bounds the global squared error and
dissipation by $C tau^4$ and gives nodal $H^1$, weighted $L^infinity$ and
strong-sum bounds. Its total velocity estimate assumes `HillSuliSpatialError`.

In the two main theorems, concrete finite element spaces and local
inequalities enter abstractly through
`SobolevInputs` (supplying Poincaré, $H^1 arrow.hook L^4$ embedding, $L^4$ and
continuous Gagliardo–Nirenberg inequalities, the $L^2$-to-$L^infinity$ inverse
estimate, and the exact or weak divergence regime) and
`MixedStokesLiftAssumptions` (separating the first-order Fortin approximation
bound from the combined mixed Stokes/Ritz projection bound @eq-stokes-approx,
which is second order in $L^2$ and first order in $H^1$, together with
continuous Stokes regularity and cellwise broken-gradient estimates). The
spatial comparison is formalized via `SpatialEvolutionData`, which supplies the
continuous PDE regularity, continuous full Stokes load and derivative bounds,
divergence-preserving spatial approximation, discrete Stokes semigroup
smoothing, projected error equation, and propagated convection-difference bound
(`SpatialEvolutionData.nonlinear_bound`) as abstract inputs.

For forced flows the formalization starts with the discrete load
representatives $F_n$. The modules `CNSAV.BodyForce`, `CNSAV.ForcedSamples`
and `CNSAV.ForceBounds` cover discrete existence and uniqueness, the work
balance, energy stability and @eq-effective-load. The interval balance
cancels the averaged load in the residual. The startup consistency estimate
also uses a uniform $H^1$ bound on the Galerkin trajectory, the cancellation
$b(v,v,v)=0$ from skew-symmetry and the convection bound @eq-B111.
For any given forced trajectory, `CNSAV.forced_regular_steps` derives the
regular-step error equations with the discrete load subtracted from the
sampled momentum residual before taking its dual norm. The first-load bound assumes
$beta_1 Sigma_1>=1/2$. The high-frequency load estimate uses a two-sided
graded mesh, $tau<=1$ and a bound on $sum_n tau_n norm(F_n)^2$. The passage
from continuous or measure-valued loads to $F_n$, weighted regularity and
the global forced convergence theorem in @sec-force are treated analytically.

For pressure, `CNSAV.ForcedStep.pressure` constructs a unique multiplier
when the full momentum equation agrees with the discrete equation on kernel
tests. The lemmas `CNSAV.PressurePair.mixed_elimination` and `unscale`
verify @eq-press-unscale for both choices of $lambda$.
`CNSAV.ForcedTrajectory.mass_rates` uses bounds on the initial increment
and startup error separately from the effective load on later steps.
The pressure lemmas cover the full-test defect decomposition, window sums,
transfer from kernel tests, fixed-space and uniform mean-pressure estimates,
time-test summation, the weighted derivative estimate for $a$, and the
gradient-shift and impulse identities. Primitive interpolation on each cell
uses endpoint error and local pressure bounds. The divergence lift, velocity
and consistency estimates, Stokes and Neumann regularity, trace and Green
formula bounds, and local time estimates enter as hypotheses. The passage
from the PDE assumptions to these bounds and the logarithmic counterexample
in @sec-pressure remain outside the formalization.

#set heading(numbering: "A.1")
#counter(heading).update((0,))
= Weighted semidiscrete smoothing <sec-appendix>

In this appendix we prove @lem-smoothing in full, including the divergence
correction present in weakly divergence-free spaces. Write
$y=partial_t bold(v)_h$ and $eta=partial_(t t) bold(v)_h$. On any fixed mesh,
@eq-semidiscrete is a smooth finite-dimensional ODE system whose $L^2$ energy
identity prevents finite-time blowup, so $bold(v)_h$ and its time derivatives
exist smoothly on $[0,T]$. Consequently, all positive-power time-weighted
initial terms vanish at $t=0$ for fixed $h$; we show below that the resulting
estimates hold with constants independent of $h$, without presuming any
$h$-uniform bound on $partial_t bold(v)_h (0)$ or $partial_(t t) bold(v)_h (0)$.

== Basic energy and the first unweighted integral

Testing @eq-semidiscrete by $bold(v)_h$ yields the energy identity
$ 1/2 dif/(dif t) norm(bold(v)_h)^2+norm(bold(v)_h)_1^2=0. $ <eq-app-energy>
From @eq-B-L2 with equal arguments,
$
  norm(B_h (bold(v)_h,bold(v)_h))<=C norm(bold(v)_h)^(1/2)norm(bold(v)_h)_1 norm(A_h bold(v)_h)^(1/2).
$ <eq-app-convection>
Testing @eq-semidiscrete by $A_h bold(v)_h$ and applying Young's inequality
gives, for $g(t)=norm(bold(v)_h (t))_1^2$,
$ g'(t)+norm(A_h bold(v)_h)^2<=C norm(bold(v)_h)^2 g(t)^2. $ <eq-app-H1-diff>
Because $g'<=f(t)g$ with $f(t)=C norm(bold(v)_h (t))^2 g(t)$ integrable on
$[0,T]$ by @eq-app-energy and $g(0)<=C norm(bold(v)^0)_1^2$ by @eq-Ph-stable,
Gronwall's inequality controls $sup_(0<=t<=T) g(t)$ without any smallness
assumption on the data; integrating @eq-app-H1-diff then gives
$ sup_(0<=t<=T) norm(bold(v)_h (t))_1^2+integral_0^T norm(A_h bold(v)_h (t))^2 dif t<=C. $ <eq-app-base>
Substituting @eq-app-convection and @eq-app-base into @eq-semidiscrete yields
$
  integral_0^T norm(y(t))^2 dif t
  <=C integral_0^T lr((norm(A_h bold(v)_h (t))^2+norm(B_h (bold(v)_h (t),bold(v)_h (t)))^2)) dif t<=C.
$ <eq-app-y-integral>

== The first time derivative

Differentiating @eq-semidiscrete once in time gives
$ y'+A_h y+B_h (bold(v)_h,y)+B_h (y,bold(v)_h)=0. $ <eq-app-y-equation>
For any $v in dot(bold(X))_h$, the skew form @eq-trilinear, two-dimensional
interpolation, and @eq-app-base imply
$
  abs(b(v,bold(v)_h,v))
  <=C norm(bold(v)_h)_1 norm(v)norm(v)_1
  +C norm(bold(v)_h)_(L^4)norm(v)^(1/2)norm(v)_1^(3/2)
  <=1/2 norm(v)_1^2+C norm(v)^2,
$ <eq-app-linear-energy>
retaining the divergence correction in the weakly divergence-free case. Since
$b(bold(v)_h,y,y)=0$, testing @eq-app-y-equation by $y$ gives
$ dif/(dif t)norm(y)^2+norm(y)_1^2<=C norm(y)^2. $
Multiplying by $t$ and integrating over $[0,t]$ produces the weight-derivative
term $integral_0^t norm(y(s))^2 dif s$, which is bounded by @eq-app-y-integral,
yielding
$ t norm(y(t))^2+integral_0^t s norm(y(s))_1^2 dif s<=C. $ <eq-app-y-L2>

To lift this estimate to $H^1$, observe that @eq-B-L2, Poincaré's inequality,
and @eq-app-base bound the linearized convective operator by
$
  norm(B_h (bold(v)_h,v)+B_h (v,bold(v)_h))
  <=C norm(v)_1^(1/2)norm(A_h v)^(1/2), quad v in dot(bold(X))_h,
$ <eq-app-linear-strong>
where the divergence term $(nabla dot v)bold(v)_h$ is estimated via
$norm(nabla v)_(L^4)norm(bold(v)_h)_(L^4)$ without requiring a uniform
$L^infinity$ bound on $bold(v)_h$. Testing @eq-app-y-equation by $A_h y$ and
applying Young's inequality therefore gives
$ dif/(dif t)norm(y)_1^2+norm(A_h y)^2<=C norm(y)_1^2. $
Multiplying by $t^2$, integrating, and using @eq-app-y-L2 to control the weight
derivative $2t norm(y)_1^2$ yields
$ t^2 norm(y(t))_1^2+integral_0^t s^2 norm(A_h y(s))^2 dif s<=C. $ <eq-app-y-H1>
From @eq-app-y-equation and @eq-app-linear-strong,
$norm(eta)^2<=C(norm(A_h y)^2+norm(y)_1^2)$, whence
$ integral_0^T s^2 norm(eta(s))^2 dif s<=C. $ <eq-app-eta-integral>

== The second time derivative in the $L^2$ norm

Differentiating @eq-app-y-equation once more gives
$ eta'+A_h eta+B_h (bold(v)_h,eta)+B_h (eta,bold(v)_h)=-2B_h (y,y). $ <eq-app-eta-equation>
For a general weakly divergence-free space, Hölder's inequality applied to the
skew form yields
$
  norm(B_h (y,y))_(-1,h)
  <=C(norm(y)_(L^4)norm(y)_1+norm(y)_(L^4)^2),
$
and hence
$
  norm(B_h (y,y))_(-1,h)^2
  <=C(norm(y)norm(y)_1^3+norm(y)^2 norm(y)_1^2).
$ <eq-app-forcing-dual>
Using the pointwise bounds $norm(y(t))<=C t^(-1/2)$ and
$norm(y(t))_1<=C t^(-1)$ from @eq-app-y-L2 and @eq-app-y-H1, we obtain
$ t^3 norm(B_h (y(t),y(t)))_(-1,h)^2<=C(t^(-1/2)+1), $ <eq-app-forcing-weight>
which is integrable near $t=0$.

Testing @eq-app-eta-equation by $eta$, repeating @eq-app-linear-energy with
coefficient $1/4$ in place of $1/2$, and absorbing the right-hand side into
another quarter of the dissipation yields
$
  dif/(dif t)norm(eta)^2+norm(eta)_1^2
  <=C norm(eta)^2+C norm(B_h (y,y))_(-1,h)^2.
$
Multiplying by $t^3$ and integrating over $[0,t]$, the weight derivative
$3integral_0^t s^2 norm(eta(s))^2 dif s$ and the lower-order integral
$integral_0^t s^3 norm(eta(s))^2 dif s<=T integral_0^t s^2 norm(eta(s))^2 dif s$
are both bounded by @eq-app-eta-integral, while @eq-app-forcing-weight controls
the forcing. Thus
$ t^3 norm(eta(t))^2+integral_0^t s^3 norm(eta(s))_1^2 dif s<=C. $ <eq-app-eta-L2>

== The second time derivative in the $H^1$ norm

From @eq-app-y-equation and @eq-app-linear-strong,
$ norm(A_h y)<=norm(eta)+C norm(y)_1^(1/2)norm(A_h y)^(1/2), $
and absorbing the last term together with @eq-app-eta-L2 and @eq-app-y-H1 gives
$ norm(A_h y(t))<=C(norm(eta(t))+norm(y(t))_1)<=C_T t^(-3/2). $ <eq-app-Ay>
Applying @eq-B-L2 then yields
$
  norm(B_h (y(t),y(t)))
  <=C norm(y(t))^(1/2)norm(y(t))_1 norm(A_h y(t))^(1/2)
  <=C_T t^(-2).
$ <eq-app-forcing-strong>
Testing @eq-app-eta-equation by $A_h eta$ and applying @eq-app-linear-strong,
@eq-app-forcing-strong, and Young's inequality produces
$
  dif/(dif t)norm(eta)_1^2+norm(A_h eta)^2
  <=C norm(eta)_1^2+C_T t^(-4).
$
Multiplying by $t^4$ and integrating (using @eq-app-eta-L2 to control both the
weight derivative and the $s^4<=T s^3$ term, while the forcing becomes a
bounded constant) gives
$ t^4 norm(eta(t))_1^2+integral_0^t s^4 norm(A_h eta(s))^2 dif s<=C, $ <eq-app-eta-H1>
which establishes $norm(partial_(t t) bold(v)_h (t))_1<=C_T t^(-2)$.

Finally, @eq-semidiscrete and @eq-app-convection give
$ norm(A_h bold(v)_h)<=norm(y)+C norm(A_h bold(v)_h)^(1/2), $
so absorption and @eq-app-y-L2 yield
$ norm(A_h bold(v)_h (t))+norm(partial_t bold(v)_h (t))<=C_T t^(-1/2). $
Combining this estimate with @eq-app-base, @eq-app-y-H1, and @eq-app-eta-H1
proves @lem-smoothing after replacing $t$ by $sigma(t)=min(1,t)$. The
constants may depend on $T$, the uniform spatial inequalities and
$norm(bold(v)^0)_1$. They are independent of $h$ and of the initial values
of $partial_t bold(v)_h$ and $partial_(t t) bold(v)_h$. #h(0.5em)#h(1fr)$square$

#heading(numbering: none)[Contributions]

The author proposed the extrapolated CN–SAV discretization for smooth initial
velocities. GPT (6.2 Astra and 6.3 Astra) contributed to extending the analysis
to solenoidal $H_0^1$ initial data on graded time meshes, including the
weighted Galerkin smoothing estimates, time-averaged consistency, the joint
velocity–scalar error identity, and the dyadic midpoint-dissipation splitting
that extends mesh-uncoupled second-order convergence from pointwise to weakly
divergence-free finite element spaces. GPT also contributed to the
fixed-datum counterexample, the sharp logarithmic estimates and their
optimality on the initial energy ball, the pressure-retaining
spatial comparison, the extensions to singular body forces
and mixed pressure recovery, manuscript drafting and revision, the Julia
implementation of the Taylor–Hood and Scott–Vogelius experiments, and the Lean
formalization within the scope outlined in @sec-conclusions.

#bibliography(bytes(bib-data.text), style: "springer-mathphys")

