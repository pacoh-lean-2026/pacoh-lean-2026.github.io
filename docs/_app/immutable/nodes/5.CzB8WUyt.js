import{a as o,f as c,t as v}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as Te,f as h,a as Se,c as y,s as t,r as x,n as i}from"../chunks/1v7Msf3L.js";import{b as be}from"../chunks/CcTWKgcm.js";import{i as Ce}from"../chunks/Da_Oyc2e.js";import{S as $,C as p,N as g}from"../chunks/Dhrx1ILH.js";import{d as Le,C as m}from"../chunks/CoEJ802k.js";const Ae=`--- snippet If
def f1 x :=
  if x < 10 then
    "small"
  else
    "big"
#eval f1 5
--- snippet Match
def f2 (n: Nat) : String :=
  match n with
  | 0 => "small"
  | 1 => "small"
  | _ => "big"
#eval f2 2
#eval f2 1
--- snippet Match-Sugar
def f2' : Nat → String
  | 0 => "small"
  | 1 => "small"
  | _ => "big"
#eval f2' 2
#eval f2' 1
--- snippet Comments
-- Line comment
/- Block comment -/
/- /- Nested Block comment -/ -/
/-- Documentation of a function -/
def documented_f (x : Nat) : Nat := x + 1
--- snippet Default Argument
def square (x : Nat) (op : Nat → Nat := λ x => x * x) := op (op x)
#eval square 5
#eval square 5 λ x => x + x
--- snippet Named Argument
#eval square (op := λ x => x + 1) 10
--- snippet Section
section
set_option pp.all true
#check λ x => x + 1
end
--- snippet Currying
def curry x y := x + y + 1
def add2 := curry 1
--- snippet Fold
#eval List.foldl
  (fun acc y => acc ++ " " ++ y)
  ""
  ["tic", "toc", "tic2", "toc2"]
--- snippet Recursion
def rec1 x := match x with
  | 0 => 1
  | y+1 => 2 + (rec1 y)
--- snippet Partial
partial def rec2 x :=
  if x == 0 then
    1
  else
    2 * (rec2 (x - 1))
--- snippet Mutual Recursion
mutual
def on x :=
  if x <= 1 then
    1
  else
    off (x - 1)
def off x :=
  if x <= 1 then
    0
  else
    on (x - 1)
end
--- snippet Let
#eval let x := 5; x + 1
def f_let x :=
  let y := x * 2
  y + y + 1
#eval f_let 10
--- snippet Let-Rec
def rect (x : Nat) :=
  let rec tri x := match x with
    | 0 => 1
    | y+1 => y + tri y
  tri x + (tri (x + 1))
--- snippet Thunk
def thunk : Unit → Nat := λ _ => 1 + 2 + 3 + 4 + 5
#eval thunk ()
--- snippet Structure
structure Point where
  x : Nat
  y : Nat := 0 -- Default value
--- snippet Pattern Matching
def swap (p : Point) : Point :=
  let { x, y } := p
  { x := y, y := x }
--- snippet Pattern Matching'
def sort (p : Point) : Point :=
  let p'@{ x, y := _ } := swap p
  if x < p.x then p else p'
--- snippet Extends
structure Point3 extends Point where
  z : Nat
#check Point3.mk
--- snippet Constructor Renaming
structure Complex where
  from2d ::
  re : Int
  im : Int
#check Complex.from2d
--- snippet Weekday
inductive Weekday where
  | monday
  | tuesday
  | wednesday
  | thursday (color : Nat)
def f : Weekday → Nat
  | .monday => 0
  | .tuesday => 1
  | .wednesday => 2
  | .thursday color => 3 + color
--- snippet Match-Nested
def f' : Option Weekday → Nat
  | .none => 0
  | .some .monday => 10
  | .some z => f z
--- snippet FakeNat
inductive FakeNat where
  | zero
  | succ (prev : FakeNat)
def toNat : FakeNat → Nat
  | .zero => 0
  | .succ prev => 1 + (toNat prev)
--- snippet Strict Positivity
inductive Bad where
  | bad (f : Bad → Bad)
--- snippet Tree
inductive Tree where
  | leaf (x : Nat)
  | branch (x : Nat) (left right : Tree)
def sumTree : Tree → Nat
  | .leaf x => x
  | .branch x left right => x + (sumTree left) + (sumTree right)

`;var Ie=c("<h2>Control Flow</h2>"),Me=c("<h3>If-Else</h3> <!> <!> <!>",1),Re=c("<h3>Match</h3> <!> <!>",1),Fe=c("Use <code>\\-&gt;</code> to type the arrow symbol.",1),Be=c("<h3>Match (Syntactic Sugar)</h3> <!> <!> <!>",1),ze=c("<h3>For? While? Break?</h3> <p>Wait until later...</p>",1),De=c("<h3>Comments</h3> <!>",1),Ee=c("<h2>Function Calls</h2>"),We=c("<h3>Default Argument</h3> <p>Functions can have default arguments.</p> <!> <!>",1),qe=c("<h3>Named Arguments</h3> <p>Provide arguments by name out-of-order</p> <!> <!>",1),Ue=c("<h3>Implicit Arguments</h3> <p>Some Lean functions take implicit arguments, represented by curly brackets.</p> <!> <!>",1),Oe=c(`In <code>x.f</code>, <code>x</code> will match with the first argument
			of <code>X.f</code> with type <code>X</code>.`,1),Ve=c(`<h3>Namespaces</h3> <p>If <code>x</code> has type <code>X</code>, <code>x.f</code> is
		syntactic sugar for <code>X.f x</code></p> <!> <!> <!>`,1),Xe=c("<h3><code>protected</code></h3> <p><code>protected</code> functions do not interact with <code>open</code></p> <!> <!>",1),je=c("<h3>Sections</h3> <p><code>section</code>...<code>end</code> pairs limit the effect of option changes, open declarations, and variable declarations</p> <!>",1),_e=c("<h3>Currying</h3> <!> <!>",1),Ge=c(`<h3>Currying</h3> <!> <p>A function of type <code>A → B → C</code> is really just <code>A → (B →
		C)</code>.</p>`,1),He=c("<h3>Fold</h3> <!> <!> <!>",1),Je=c("<h3>Other alternatives to loops</h3> <!>",1),Ke=c("<h3>Recursion</h3> <!> <!>",1),Qe=c("<h3>Recursion</h3> <p>Use <code>partial</code> when Lean fails to prove termination</p> <!> <!>",1),Ye=c("<h3>Mutual Recursion</h3> <p>Mutual recursion can only occur within <code>mutual</code> blocks!</p> <!> <!>",1),Ze=c("<h2>Additional Conveniences</h2>"),et=c("<h3>Let Expression</h3> <!> <!>",1),tt=c("<h3><code>let rec</code></h3> <p>Recursion inside a function</p> <!> <!>",1),rt=c("<h3>Sub-functions</h3> <!> <!>",1),ot=c("<h3>Tuples</h3> <!> <!>",1),nt=c("<h3>The Unit Type</h3> <p>The unit type carries no information and is equivalent to an empty tuple.</p> <!> <!>",1),at=c("<h3>Exercise</h3> <p>Generate this string using <code>String.intercalate</code>, <code>List.foldl</code>, and <code>List.range</code></p> <!>",1),st=c("<h2>Structures</h2>"),lt=c(`<h3>Product Type</h3> <p>If $A$ and $B$ are two sets, their <i>Cartesian product</i> consists of
		pairs of elements from $a$ and $b$</p> <p>$$ |A \\times B| = |A| \\cdot |B|$$</p>`,1),dt=c("<h3>Structure</h3> <p>This is a <i>product type</i></p> <!> <!> <!>",1),it=c("Use <code>\\&lt;</code> to type <code>⟨</code>.",1),ct=c('<h3>Abbreviation</h3> <!> <aside class="notes">This does not change the existing point. It creates a new point.</aside> <!>',1),$t=c("<h3>Exercise</h3> <p>Create a function which sorts the elements of a point</p> <!> <!>",1),ut=c("<h3>Pattern Matching</h3> <!>",1),vt=c(`<code>@</code> refers to the undestructed structure in pattern
			matching.`,1),pt=c("<h3>Pattern Matching</h3> <!> <!>",1),ht=c("<h3>Structure Inheritance</h3> <p>A structure can derive from another using <code>extends</code></p> <!> <!> <!>",1),ft=c("<h3>Constructor Renaming</h3> <!> <!>",1),_t=c("<h2>Inductive</h2>"),mt=c(`<h3>Sum Type</h3> <p>If $A$ and $B$ are two disjoint sets, their <i>disjoint union</i> consists of
		either elements from $a$ or elements from $b$</p> <p>$$ |A \\sqcup B| = |A| + |B|$$</p>`,1),gt=c("<h3>Inductive</h3> <p>This is a <i>sum type</i></p> <!> <!>",1),yt=c("<h3>Nested Match</h3> <!>",1),xt=c("Inductive types can be mutually inductive in a <code>mutual</code> block.",1),Pt=c("<h3>Recursive Inductive</h3> <!> <!> <!>",1),kt=c(`<h3>Strict Positivity</h3> <p>Recursive inductives must occur in <a href="https://lean-lang.org/doc/reference/latest////The-Type-System/Inductive-Types/#strict-positivity">strictly
		positive</a> positions. This excludes function arguments</p> <!> <!> <!>`,1),Nt=c("<h3>Tree</h3> <!> <!>",1),wt=c(`<h3>Exercise</h3> <p>Define an infix traversal function. Hint: <code>x :: xs</code> adds an
		element to the front of a list. <code>xs ++ ys</code> concatenates two
		lists.</p> <!>`,1),Tt=c('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section>',1);function Rt(me,S){Te(S,!1);const b="Control Flow, Recursion, Structures, Inductives",_=Le(Ae);var ge={lectureTitle:b};Ce();var C=Tt(),P=h(C),ye=y(P);ye.textContent="Control Flow, Recursion, Structures, Inductives",x(P);var k=t(P,2),L=y(k);$(L,{children:(n,u)=>{var e=Ie();o(n,e)},$$slots:{default:!0}});var A=t(L,2);$(A,{children:(n,u)=>{var e=Me(),r=t(h(e),2);m(r,{lines:"1|2-3|4-5|6",get code(){return _},key:"If"});var l=t(r,2);p(l,{category:"message",children:(d,a)=>{i();var f=v('"small"');o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=v("The else branch is mandatory.");o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var I=t(A,2);$(I,{children:(n,u)=>{var e=Re(),r=t(h(e),2);m(r,{lines:"1|2|3-5|6-7",get code(){return _},key:"Match"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v(`"big"
"small"`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var M=t(I,2);$(M,{children:(n,u)=>{var e=Be(),r=t(h(e),2);m(r,{lines:"1|2-4|5-6",get code(){return _},key:"Match-Sugar"});var l=t(r,2);p(l,{category:"message",children:(d,a)=>{i();var f=v(`"big"
"small"`);o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=Fe();i(2),o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var R=t(M,2);$(R,{children:(n,u)=>{var e=ze();i(2),o(n,e)},$$slots:{default:!0}});var xe=t(R,2);$(xe,{children:(n,u)=>{var e=De(),r=t(h(e),2);m(r,{lines:"1|2-3|4",get code(){return _},key:"Comments"}),o(n,e)},$$slots:{default:!0}}),x(k);var N=t(k,2),F=y(N);$(F,{children:(n,u)=>{var e=Ee();o(n,e)},$$slots:{default:!0}});var B=t(F,2);$(B,{children:(n,u)=>{var e=We(),r=t(h(e),4);m(r,{get code(){return _},key:"Default Argument"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v(`625
20`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var z=t(B,2);$(z,{children:(n,u)=>{var e=qe(),r=t(h(e),4);m(r,{get code(){return _},key:"Named Argument"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("12");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var D=t(z,2);$(D,{children:(n,u)=>{var e=Ue(),r=t(h(e),4);p(r,{children:(s,d)=>{i();var a=v("#check List.map");o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",lines:"true",children:(s,d)=>{i();var a=v();a.nodeValue=`
List.map.{u, v} {α : Type u} {β : Type v} (f : α → β) : List α → List β
`,o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var E=t(D,2);$(E,{children:(n,u)=>{var e=Ve(),r=t(h(e),4);p(r,{lines:"true",children:(d,a)=>{i();var f=v(`#check String.intercalate
#eval ", ".intercalate ["Apple", "Orange"]`);o(d,f)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",lines:"true",children:(d,a)=>{i();var f=v(`String.intercalate (s : String) : List String → String
"Apple, Orange"`);o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=Oe();i(8),o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var W=t(E,2);$(W,{children:(n,u)=>{var e=Xe(),r=t(h(e),4);p(r,{category:"ref",children:(s,d)=>{i();var a=v("protected def Nat.add (x y : Nat) := ...");o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v(`open Nat
#eval add 1 5 -- Not permitted`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var q=t(W,2);$(q,{children:(n,u)=>{var e=je(),r=t(h(e),4);m(r,{get code(){return _},key:"Section"}),o(n,e)},$$slots:{default:!0}});var U=t(q,2);$(U,{children:(n,u)=>{var e=_e(),r=t(h(e),2);p(r,{children:(s,d)=>{i();var a=v(`def f x y := x + y + 1

#check (f)
#check f 5
#check f 1 2`);o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",lines:"true",children:(s,d)=>{i();var a=v(`f : Nat → Nat → Nat
f 5 : Nat → Nat
f 1 2 : Nat`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var O=t(U,2);$(O,{children:(n,u)=>{var e=Ge(),r=t(h(e),2);m(r,{get code(){return _},key:"Currying"}),i(2),o(n,e)},$$slots:{default:!0}});var V=t(O,2);$(V,{children:(n,u)=>{var e=_e(),r=t(h(e),2);p(r,{children:(s,d)=>{i();var a=v(`def f := List.map String.length
#eval f ["123"]`);o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("[3]");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var X=t(V,2);$(X,{children:(n,u)=>{var e=He(),r=t(h(e),2);m(r,{lines:"1|2|3|4",get code(){return _},key:"Fold"});var l=t(r,2);p(l,{category:"message",lines:"true",children:(d,a)=>{i();var f=v('" tic toc tic2 toc2"');o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=v('Folds are an idiomatic way to implement "loops" in functional programming.');o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var j=t(X,2);$(j,{children:(n,u)=>{var e=Je(),r=t(h(e),2);p(r,{children:(l,s)=>{i();var d=v(`#check List.map
#check List.foldl
#check List.filter
#check List.filterMap
#check List.flatten`);o(l,d)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var G=t(j,2);$(G,{children:(n,u)=>{var e=Ke(),r=t(h(e),2);m(r,{get code(){return _},key:"Recursion"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v("#eval rec1 5 -- 11");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var H=t(G,2);$(H,{children:(n,u)=>{var e=Qe(),r=t(h(e),4);m(r,{get code(){return _},key:"Partial"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v("#eval rec2 5 -- 32");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var Pe=t(H,2);$(Pe,{children:(n,u)=>{var e=Ye(),r=t(h(e),4);m(r,{lines:"1,12|2-11",get code(){return _},key:"Mutual Recursion"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v("#eval f 5 -- 1");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}}),x(N);var w=t(N,2),J=y(w);$(J,{children:(n,u)=>{var e=Ze();o(n,e)},$$slots:{default:!0}});var K=t(J,2);$(K,{children:(n,u)=>{var e=et(),r=t(h(e),2);m(r,{get code(){return _},key:"Let"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v(`6
41`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var Q=t(K,2);$(Q,{children:(n,u)=>{var e=tt(),r=t(h(e),4);m(r,{get code(){return _},key:"Let-Rec"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v("#eval rect 15 -- 227");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var Y=t(Q,2);$(Y,{children:(n,u)=>{var e=rt(),r=t(h(e),2);p(r,{children:(s,d)=>{i();var a=v(`def f x :=
  g (g x)
  where
  g y := y * 2
#eval f 10`);o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("40");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var Z=t(Y,2);$(Z,{children:(n,u)=>{var e=ot(),r=t(h(e),2);p(r,{children:(s,d)=>{i();var a=v(`def f x := (3 * x, 2 * x)

#eval (f 5).fst`);o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("15");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var ee=t(Z,2);$(ee,{children:(n,u)=>{var e=nt(),r=t(h(e),4);m(r,{get code(){return _},key:"Thunk"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("15");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var ke=t(ee,2);$(ke,{children:(n,u)=>{var e=at(),r=t(h(e),4);p(r,{children:(l,s)=>{i();var d=v(`"
  *
 ***
*****
  *
  *
"`);o(l,d)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}}),x(w);var T=t(w,2),te=y(T);$(te,{children:(n,u)=>{var e=st();o(n,e)},$$slots:{default:!0}});var re=t(te,2);$(re,{children:(n,u)=>{var e=lt();i(4),o(n,e)},$$slots:{default:!0}});var oe=t(re,2);$(oe,{children:(n,u)=>{var e=dt(),r=t(h(e),4);m(r,{get code(){return _},key:"Structure"});var l=t(r,2);p(l,{children:(d,a)=>{i();var f=v(`#check Point.mk
#check Point.x`);o(d,f)},$$slots:{default:!0}});var s=t(l,2);p(s,{category:"message",children:(d,a)=>{i();var f=v(`Point.mk (x y : Nat) : Point
Point.x (self : Point) : Nat`);o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var ne=t(oe,2);$(ne,{children:(n,u)=>{var e=ct(),r=t(h(e),2);p(r,{children:(s,d)=>{i();var a=v();a.nodeValue=`
#eval ({ x := 4, y := 5 }: Point) -- { x := 4, y := 5 }
#eval let p1 := Point.mk 1 2; { p1 with y := 5 } -- { x := 1, y := 5 }
#eval ( ⟨2, 3⟩: Point ) -- { x := 2, y := 3 }
`,o(s,a)},$$slots:{default:!0}});var l=t(r,4);g(l,{category:"program",children:(s,d)=>{i();var a=it();i(4),o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var ae=t(ne,2);$(ae,{children:(n,u)=>{var e=$t(),r=t(h(e),4);p(r,{children:(s,d)=>{i();var a=v();a.nodeValue=`
def f (p : Point) := ...
#eval f { x := 2, y := 1 }
`,o(s,a)},$$slots:{default:!0}});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v();a.nodeValue=`
{ x := 1, y := 2 }
`,o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var se=t(ae,2);$(se,{children:(n,u)=>{var e=ut(),r=t(h(e),2);m(r,{get code(){return _},key:"Pattern Matching"}),o(n,e)},$$slots:{default:!0}});var le=t(se,2);$(le,{children:(n,u)=>{var e=pt(),r=t(h(e),2);m(r,{get code(){return _},key:"Pattern Matching'"});var l=t(r,2);g(l,{category:"program",children:(s,d)=>{var a=vt();i(),o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var de=t(le,2);$(de,{children:(n,u)=>{var e=ht(),r=t(h(e),4);m(r,{get code(){return _},key:"Extends"});var l=t(r,2);p(l,{category:"message",children:(d,a)=>{i();var f=v("Point3.mk (toPoint : Point) (z : Nat) : Point3");o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=v(`Diamond inheritance and field overriding are both allowed. Duplicate field names
			will be deduplicated.`);o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var Ne=t(de,2);$(Ne,{children:(n,u)=>{var e=ft(),r=t(h(e),2);m(r,{get code(){return _},key:"Constructor Renaming"});var l=t(r,2);p(l,{category:"message",children:(s,d)=>{i();var a=v("Complex.from2d (re im : Int) : Complex");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}}),x(T);var ie=t(T,2),ce=y(ie);$(ce,{children:(n,u)=>{var e=_t();o(n,e)},$$slots:{default:!0}});var $e=t(ce,2);$($e,{children:(n,u)=>{var e=mt();i(4),o(n,e)},$$slots:{default:!0}});var ue=t($e,2);$(ue,{children:(n,u)=>{var e=gt(),r=t(h(e),4);m(r,{get code(){return _},key:"Weekday"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v(`#check f .tuesday
#check f (.thursday 5)`);o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var ve=t(ue,2);$(ve,{children:(n,u)=>{var e=yt(),r=t(h(e),2);m(r,{get code(){return _},key:"Match-Nested"}),o(n,e)},$$slots:{default:!0}});var pe=t(ve,2);$(pe,{children:(n,u)=>{var e=Pt(),r=t(h(e),2);m(r,{get code(){return _},key:"FakeNat"});var l=t(r,2);p(l,{children:(d,a)=>{i();var f=v("#eval toNat (.succ (.succ .zero))");o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"program",children:(d,a)=>{i();var f=xt();i(2),o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var he=t(pe,2);$(he,{children:(n,u)=>{var e=kt(),r=t(h(e),4);m(r,{hasError:!0,get code(){return _},key:"Strict Positivity"});var l=t(r,2);p(l,{category:"message",children:(d,a)=>{i();var f=v("(kernel) arg #1 of 'Bad.bad' has a non positive occurrence of the datatypes being declared");o(d,f)},$$slots:{default:!0}});var s=t(l,2);g(s,{category:"math",children:(d,a)=>{i();var f=v(`This restriction ensures Lean's type system remains self-consistent.
			For more details on why they exist, see the computation/termination
			lecture.`);o(d,f)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var fe=t(he,2);$(fe,{children:(n,u)=>{var e=Nt(),r=t(h(e),2);m(r,{get code(){return _},key:"Tree"});var l=t(r,2);p(l,{children:(s,d)=>{i();var a=v("#eval sumTree (.branch 5 (.leaf 2) (.leaf 0))");o(s,a)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}});var we=t(fe,2);return $(we,{children:(n,u)=>{var e=wt(),r=t(h(e),4);p(r,{children:(l,s)=>{i();var d=v(`inductive Tree where
  | leaf (x : Nat)
  | branch (x : Nat) (left right : Tree)
def infixTraverse : Tree → List Nat
  ...`);o(l,d)},$$slots:{default:!0}}),o(n,e)},$$slots:{default:!0}}),x(ie),o(me,C),be(S,"lectureTitle",b),Se(ge)}export{Rt as component};
