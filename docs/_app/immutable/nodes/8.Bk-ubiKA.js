import{a as n,f as c,t as h}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as De,f as $,a as Ie,c as P,s as t,r as x,n as d}from"../chunks/1v7Msf3L.js";import{b as je}from"../chunks/CcTWKgcm.js";import{i as Ue}from"../chunks/Da_Oyc2e.js";import{M as Be}from"../chunks/DsdTLa8A.js";import{S as u,C as v,N as y}from"../chunks/Dhrx1ILH.js";import{d as Oe,C as _}from"../chunks/CoEJ802k.js";const He=`--- snippet Type
#check 1
#check "Hi"
#check fun (x: Nat) => x + 1
--- snippet Dependent Type
#check List Nat
#check List
#check (List)
--- snippet Dependent Function Type
def duplicate { α } (x : α) := [x, x]
#check duplicate
#eval duplicate 1
--- snippet Type Universes
example : Type 1 := Type
example : Type 2 := Type 1
example : Type 1 := Type → Type
--- snippet Polymorphic Vec
structure Vec2 (α) where
  x : α
  y : α
#check Vec2.mk 1 2
--- snippet Type of Function
#check Type 5 → Type 4
--- snippet Universe Polymorphism
def duplicate'.{u} { α : Type u } (x : α) := [x, x]
#check duplicate
--- snippet Either
inductive Either (α : Type u) (β : Type v) : Type (max u v) where
  | left : α → Either α β
  | right : α → Either α β
--- snippet Function on Either
def replicate { α β } (e : Either α β): Either (List α) (List β) :=
  match e with
  | .left x => .left [x, x]
  | .right y => .left [y, y, y]
--- end

namespace Sandbox
--- snippet Type Class Attempt
structure Contracat ( α ) where
  contracat : α → α → α

def instStringContracat : Contracat String := ⟨λ a b ↦
  let b' := String.foldl (λ acc ch => ch.toString ++ acc) "" b
  a ++ b'⟩

#eval instStringContracat.contracat "abc" "123"
--- end
end Sandbox

--- snippet Type Class
class Contracat (α) where
  contracat : α → α → α

instance : Contracat String where
  contracat a b:=
    let b' := String.foldl (λ acc ch => ch.toString ++ acc) "" b
    a ++ b'

#eval Contracat.contracat "123" "abc"
#check instContracatString
--- snippet Contracat of String
instance : Contracat (List α) where
  contracat a b:=
    a ++ b.reverse

#eval Contracat.contracat [1,2] [3,4]
--- snippet Duplicate
class Duplicate (α) where
  duplicate : α → α
class Quadruplicate (α) extends Duplicate α where
  quadruplicate : α → α := duplicate ∘ duplicate

instance : Duplicate Nat where
  duplicate x := x * 2
instance : Quadruplicate Nat where

#eval Quadruplicate.quadruplicate 2
--- end

--- snippet Point BEq
structure Point where
  x : Nat
  y : Nat

instance : BEq Point where
  beq p1 p2 :=
    p1.x == p2.x && p1.y == p2.y

#eval ({ x := 5, y := 4 } : Point) == ({ x := 5, y := 4 } : Point)
--- snippet Vec2 BEq
structure Vec2 where
  x : Nat
  y : Nat
  deriving BEq
#eval ({ x := 5, y := 4 } : Vec2) == ({ x := 5, y := 4 } : Vec2)
--- snippet Vec2 Add
instance : Add Vec2 where
  add p q := ⟨p.x + q.x, p.y + q.y⟩

#eval (⟨3, 4⟩: Vec2) + (⟨5, 6⟩: Vec2)
--- snippet Monoid
class Monoid (α) where
  mul : α → α → α
  identity : α

instance instMonoidNatAdd : Monoid Nat where
  mul a b := a + b
  identity := 0
@[default_instance default]
instance instMonoidNatMul : Monoid Nat where
  mul a b := a * b
  identity := 1

#eval Monoid.mul 5 5
--- snippet Functions on Monoid
def square { α } [Monoid α] (x : α) := Monoid.mul x x

#eval square 5
#eval @square Nat instMonoidNatAdd 5
#eval @square Nat instMonoidNatMul 5
--- end

--- snippet OfNat
structure Complex where
  x : Nat
  y : Nat

instance : OfNat Complex n where
  ofNat := ⟨n, 0⟩

#eval (OfNat.ofNat 5 : Complex)
--- snippet Coercion
instance : Coe String Nat where
  coe s := s.length

#eval ("hi" : Nat)
--- snippet Pair
structure Pair (α) where
  x : α
  y : α
def Pair.toString (p : Pair Nat) : String := s!"({p.x}, {p.y})"
--- snippet Pair Functor
instance : Functor Pair where
  map f p := { x := f p.x, y := f p.y }
#eval Functor.map (· + 1) (⟨2,4⟩: Pair Nat) |>.toString
--- snippet Unlawful Functor
instance unlawful : Functor Pair where
  map f p := { x := f p.y, y := f p.x }
#eval unlawful.map (id ∘ (· + 1)) (⟨2,4⟩: Pair Nat) |>.toString
#eval unlawful.map id (unlawful.map (· + 1) (⟨2,4⟩: Pair Nat)) |>.toString
`;var Re=c("<h2>Types</h2>"),We=c("<h3>Every expression has a Type</h3> <!> <!>",1),ze=c('<h3>Dependent Types</h3> <p><code>List Nat</code> is a type. <code>Nat</code> is a type. What is <code>List</code>?</p> <!> <!> <p class="fragment">It is a function from a type to a type</p>',1),Qe=c("<h3>Dependent Function Types</h3> <p>A function type is <b>dependent</b> when the image is parameterized over an argument</p> <!> <!>",1),Ge=c("<h3>Type Universes</h3> <p>Every type resides in a universe</p> ",1),Ye=c("Use the <code>example</code> command to check if the type of an expression matches expectation.",1),Je=c("<h3>Type Universes</h3> <!> <!>",1),Ke=c("<h3>Dependent Structure Types</h3> <p>A structure or inductive can also take a parameter.</p> <!> <!>",1),Xe=c("<h3>Dependent Inductive Types</h3> <!>",1),Ze=c("<h3>The <code>List</code> Type</h3> <p>A list is either empty or a head and a tail.</p> <!>",1),et=c(`<h3>Type of a Function</h3> <!> <!> <p>A function type whose arguments are in $\\Type(n)$ and
		$\\Type(m)$, is in $\\Type(1+\\max(n,m))$</p> <aside class="notes">This is done to prevent paradoxes similar to Russell's paradox.</aside>`,1),tt=c(`Use <code>universe</code> to define a type universe variable in the
			current section.`,1),rt=c("<h3>Universe Polymorphism</h3> <!> <!> <p>When the universe level is not known, it can be polymorphized</p> <!>",1),at=c("<h3>Universe Polymorphism</h3> <!> <!> <p>Type universe variables are automatically inserted.</p>",1),nt=c("<code>set_option autoImplicit false</code> disallows the automatic generation of type variables.",1),ot=c("<h3>Universe Polymorphism</h3> <!> <!>",1),st=c("Lean's version of the <code>Either</code> type is the <code>Except</code> type.",1),lt=c("<h3>Either</h3> <!> <p>We can also define polymorphic inductive types with each parameter in a different universe</p> <!>",1),dt=c("<h3>Functions on Either</h3> <!>",1),it=c("<h2>Type Classes and Instances</h2>"),ct=c("<h3>Function Overloading</h3> <p>Can we define a function like this?</p> <!>",1),ut=c("<h3>Attempt at a Type Class</h3> <!> <!>",1),pt=c("<h3>Type Class</h3> <p>Lean's type class works in the same way!</p> <!> <!>",1),$t=c("<h3>Type Class</h3> <p>We can define a <code>Contracat</code> instance for strings</p> <!> <!>",1),ht=c("Use the <code>∘</code> operator to chain two functions.",1),vt=c("<h3>Inheritance of Type Class</h3> <p>One type class can inherit another</p> <!> <!> <!>",1),ft=c("<h3><code>BEq</code></h3> <p>The <code>BEq</code> type class defines Boolean equality</p> <!>",1),_t=c("Use the <code>deriving</code> keyword to create an automatically generated instance.",1),mt=c("<h3><code>BEq</code></h3> <!> <!>",1),yt=c("<h3><code>Add</code></h3> <!> <!>",1),gt=c("<h3>Common Type Classes</h3> <!>",1),Pt=c("<h3>Deriving</h3> <p>Automatic derivations exist for the following type classes</p> <ul><li><code>BEq</code>: Boolean equality</li> <li><code>DecidableEq</code>: Decidable equality</li> <li><code>Hashable</code>: Hashing</li> <li><code>Inhabited</code>: Default value exists</li> <li><code>Nonempty</code>: A value is non-empty but not constructible</li> <li><code>Ord</code>: Ordering</li> <li><code>Repr</code>: Representation as text</li> <li><code>SizeOf</code></li> <li><code>TypeName</code>: Dynamic type</li></ul>",1),xt=c("<h3>Class Abbreviation</h3> <p>Use <code>class abbrev</code> to generate an automatic instance</p> <!> is equivalent to <!>",1),Tt=c("<h3>Multiple Instances</h3> <!> <!>",1),bt=c("The <code>@</code> prefix makes a function's arguments explicit.",1),kt=c('<h3>Instance Arguments</h3> <p>Functions can take "Instance Implicit" arguments?</p> <!> <!> <!>',1),wt=c("<h3>Instance Search</h3> <p>How does Lean decide which instance to use?</p> <ul><li>Local instances are preferred to global instances</li> <li>An instance can be selected only if its parameters can be instantiated</li> <li>Priorities are used as tiebreaker</li></ul>",1),Ct=c(`<h3><code>outParam</code></h3> <p><code>outParam</code> tells Lean to infer <code>?γ</code> automatically
		based on the first <code>HMul</code> typeclass instance it finds for <code>?α</code> and <code>?β</code>.</p> <!>`,1),Mt=c("<h2>Other Type Classes</h2>"),Nt=c("<h3><code>OfNat</code></h3> <p>Represent any type by a natural number</p> <!> <!>",1),Lt=c(`<h3>Coercions</h3> <p>The <code>Coe</code> type allows implicit conversion</p> <!> <!> <!> <!> <aside class="notes">It is common to use the same symbol for equivalent values in different
			contextes.</aside>`,1),Vt=c(`<h3>Inhabited</h3> <p>The type class <code>Inhabited</code> represents a type having a
		default value.</p> <!>`,1),Et=c(`<h3>Exercise</h3> <p>Implement a complex integer type with <code>Int</code>, and equip it
		with the four arithmetic operations.</p>`,1),St=c("<h2>Functor</h2>"),At=c("You can also write <code>Functor.map</code> as <code>&lt;$&gt;</code>.",1),Ft=c("<h3>Functor</h3> <!> <!>",1),qt=c("<h3>Pair</h3> <!>",1),Dt=c("<h3>Pair as a Functor</h3> <!>",1),It=c("<h3>Functor Laws</h3> <ul><li><b>Identity</b>: <code>map id m = m</code></li><li><b>Associativity</b>: <code>map f (map g m) = map (f ∘ g) m</code></li></ul>",1),jt=c("<h3>Unlawful Functor</h3> <!>",1),Ut=c(`<h3>Exercise</h3> <p>Define <code>List</code> as a <code>Functor</code> and check that the
		functor is lawful.</p>`,1),Bt=c("<h2>Interlude: Setting up a Lean Project</h2>"),Ot=c("<h3>Why Setup a Lean Project?</h3> <p>Create a Lean project when you need to</p> <ul><li>Use dependencies</li> <li>Have multiple inter-dependent files</li> <li>Build shared libraries</li></ul>",1),Ht=c("If you forget about a <code>lake</code> command, use the <code>-h</code> flag to read its manual.",1),Rt=c("<h3><code>lake</code></h3> <p><code>lake</code> is Lean's build system. It comes bundled with a Lean installation.</p> <!> <!>",1),Wt=c(`The similar <code>lake init</code> command creates a project in the
			current directory.`,1),zt=c("<h3>Creating a Lean project</h3> <!> <!>",1),Qt=c("<h3>Components of a Lean project</h3> <ul><li><code>Main.lean</code>: Executable entry (not generated for library projects)</li> <li><code>MyProject/</code>: Lean source code</li> <li><code>MyProject.lean</code>: Lean library root</li> <li><code>README.md</code>: Documentation stub</li> <li><code>lakefile.toml</code>: Project specification</li> <li><code>lean-toolchain</code>: Lean version pin</li> <li>A Git repository is also generated by default</li></ul>",1),Gt=c("Build outputs are in <code>.lake/</code> if you need them.",1),Yt=c("<h3>Build commands</h3> <!> <!>",1),Jt=c("<h3>Dependency Management</h3> <p>Add a dependency by modifying the <code>lakefile.toml</code> file</p> <!>",1),Kt=c("<h3>Dependency Management</h3> <p>Execute <code>lake update</code> to generate a <i>manifest file</i></p> <!>",1),Xt=c("<h3>Dependency Management</h3> <p>Aesop is now available after updating</p> <!>",1),Zt=c("<h3>Exercise</h3> <p>Setup a Lean project and replicate the <code>cat</code> command</p>",1),er=c("<h3>Installing the Mathlib dependency</h3> <p>Create a library project with <code>lake</code>, and add</p> <!>",1),tr=c(`<h3>Fetching cache</h3> <p><code>lake exe cache get</code> downloads a pre-built cache so you
		don't have to build Mathlib (takes a while!)</p> <!>`,1),rr=c("<h3>Loogle</h3> <p>Use <code>https://loogle.lean-lang.org/</code> to find definitions.</p>",1),ar=c('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section>',1);function pr(Ne,M){De(M,!1);const N="Type Polymorphism, Classes and Instances",f=Oe(He);var Le={lectureTitle:N};Ue();var L=ar(),T=$(L),Ve=P(T);Ve.textContent="Type Polymorphism, Classes and Instances",x(T);var b=t(T,2),V=P(b);u(V,{children:(r,p)=>{var e=Re();n(r,e)},$$slots:{default:!0}});var E=t(V,2);u(E,{children:(r,p)=>{var e=We(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Type"});var s=t(a,2);v(s,{lines:"true",category:"message",children:(l,i)=>{d();var o=h(`Nat
String
Nat → Nat`);n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var S=t(E,2);u(S,{children:(r,p)=>{var e=ze(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Dependent Type"});var s=t(a,2);v(s,{lines:"true",category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
Type
List.{u} (α : Type u) : Type u
List : Type u_1 → Type u_1
`,n(l,o)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var A=t(S,2);u(A,{children:(r,p)=>{var e=Qe(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Dependent Function Type"});var s=t(a,2);v(s,{lines:"true",category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
duplicate.{u_1} {α : Type u_1} (x : α) : List α
[1, 1]
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var F=t(A,2);u(F,{children:(r,p)=>{var e=Ge(),a=t($(e),3);a.nodeValue=` 
		\\[
			\\mathsf{Type}
			= \\mathsf{Type}\\,0
			\\in \\mathsf{Type}\\,1
			\\in \\mathsf{Type}\\,2
			\\in \\cdots
		\\]
`,n(r,e)},$$slots:{default:!0}});var q=t(F,2);u(q,{children:(r,p)=>{var e=Je(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Type Universes"});var s=t(a,2);y(s,{fragment:"true",category:"program",children:(l,i)=>{d();var o=Ye();d(2),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var D=t(q,2);u(D,{children:(r,p)=>{var e=Ke(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Polymorphic Vec"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
{ x := 1, y := 2 } : Vec2 Nat
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var I=t(D,2);u(I,{children:(r,p)=>{var e=Xe(),a=t($(e),2);v(a,{category:"ref",children:(s,l)=>{d();var i=h();i.nodeValue=`
inductive Option (α) where
  /-- No value. -/
  | none : Option α
  /-- Some value of type \`α\`. -/
  | some (val : α) : Option α
`,n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var j=t(I,2);u(j,{children:(r,p)=>{var e=Ze(),a=t($(e),4);v(a,{category:"ref",children:(s,l)=>{d();var i=h();i.nodeValue=`
inductive List (α) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α
`,n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var U=t(j,2);u(U,{children:(r,p)=>{var e=et(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Type of Function"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h("Type 5 → Type 4 : Type 6");n(l,o)},$$slots:{default:!0}}),d(4),n(r,e)},$$slots:{default:!0}});var B=t(U,2);u(B,{animate:!0,children:(r,p)=>{var e=rt(),a=t($(e),2);v(a,{id:"universe-polymorphism",children:(i,o)=>{d();var m=h();m.nodeValue=`
def duplicate'.{u} { α : Type u } (x : α) := [x, x]
#check duplicate'
`,n(i,m)},$$slots:{default:!0}});var s=t(a,2);v(s,{id:"message",category:"ref",children:(i,o)=>{d();var m=h();m.nodeValue=`
duplicate'.{u} {α : Type u} (x : α) : List α
`,n(i,m)},$$slots:{default:!0}});var l=t(s,4);y(l,{category:"program",children:(i,o)=>{d();var m=tt();d(2),n(i,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var O=t(B,2);u(O,{animate:!0,children:(r,p)=>{var e=at(),a=t($(e),2);v(a,{id:"universe-polymorphism",children:(l,i)=>{d();var o=h();o.nodeValue=`
def duplicate { α } (x : α) := [x, x]
#check duplicate
`,n(l,o)},$$slots:{default:!0}});var s=t(a,2);v(s,{id:"message",category:"ref",children:(l,i)=>{d();var o=h();o.nodeValue=`
duplicate.{u_1} {α : Type u} (x : α) : List α
`,n(l,o)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var H=t(O,2);u(H,{animate:!0,children:(r,p)=>{var e=ot(),a=t($(e),2);v(a,{category:"ref",children:(l,i)=>{d();var o=h();o.nodeValue=`
def map.{u, v} {α : Type u} {β : Type v}
    (f : α → β) :
    List.{u} α → List.{v} β
  | [] => []
  | x :: xs => f x :: map f xs
`,n(l,o)},$$slots:{default:!0}});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{var o=nt();d(),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var R=t(H,2);u(R,{children:(r,p)=>{var e=lt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Either"});var s=t(a,4);y(s,{category:"program",children:(l,i)=>{d();var o=st();d(4),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Ee=t(R,2);u(Ee,{children:(r,p)=>{var e=dt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Function on Either"}),n(r,e)},$$slots:{default:!0}}),x(b);var k=t(b,2),W=P(k);u(W,{children:(r,p)=>{var e=it();n(r,e)},$$slots:{default:!0}});var z=t(W,2);u(z,{children:(r,p)=>{var e=ct(),a=t($(e),4);v(a,{children:(s,l)=>{d();var i=h();i.nodeValue=`
def contracat { u } (a b : u) := ??
#eval contracat "abc" "123" -- "abc321"
#eval contracat [1, 2] [3, 4] -- [1, 2, 4, 3]
#eval contracat 12 34 -- 1243
`,n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Q=t(z,2);u(Q,{children:(r,p)=>{var e=ut(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Type Class Attempt"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h('"abc321"');n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var G=t(Q,2);u(G,{children:(r,p)=>{var e=pt(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Type Class"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
"123cba"
instContracatString : Contracat String
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Y=t(G,2);u(Y,{children:(r,p)=>{var e=$t(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Contracat of String"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
[1, 2, 4, 3]
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var J=t(Y,2);u(J,{children:(r,p)=>{var e=vt(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Duplicate"});var s=t(a,2);v(s,{category:"message",children:(i,o)=>{d();var m=h("8");n(i,m)},$$slots:{default:!0}});var l=t(s,2);y(l,{category:"program",children:(i,o)=>{d();var m=ht();d(2),n(i,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var K=t(J,2);u(K,{animate:!0,children:(r,p)=>{var e=ft(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Point BEq"}),n(r,e)},$$slots:{default:!0}});var X=t(K,2);u(X,{animate:!0,children:(r,p)=>{var e=mt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Vec2 BEq"});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{d();var o=_t();d(2),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Z=t(X,2);u(Z,{children:(r,p)=>{var e=yt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Vec2 Add"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
{ x := 8, y := 10 }
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ee=t(Z,2);u(ee,{children:(r,p)=>{var e=gt(),a=t($(e),2);Be(a,{children:(s,l)=>{d();var i=h();i.nodeValue="\n| Expression | Desugared |\n|------------|-----------|\n| `x + y`    | `HAdd.hAdd x y` |\n| `x - y`    | `HSub.hSub x y` |\n| `x * y`    | `HMul.hMul x y` |\n| `x / y`    | `HDiv.hDiv x y` |\n| `x &&& y`    | `HAnd.hAnd x y` |\n| `~~~ x`    | `Complement.complement x` |\n",n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var te=t(ee,2);u(te,{children:(r,p)=>{var e=Pt();d(4),n(r,e)},$$slots:{default:!0}});var re=t(te,2);u(re,{children:(r,p)=>{var e=xt(),a=t($(e),4);v(a,{children:(l,i)=>{d();var o=h("class abbrev AddMul (α : Type u) := Add α, Mul α");n(l,o)},$$slots:{default:!0}});var s=t(a,2);v(s,{children:(l,i)=>{d();var o=h();o.nodeValue=`
class AddMul (α : Type u) extends Add α, Mul α
instance [Add α] [Mul α] : AddMul α where
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ae=t(re,2);u(ae,{children:(r,p)=>{var e=Tt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Monoid"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h("25");n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ne=t(ae,2);u(ne,{children:(r,p)=>{var e=kt(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"Functions on Monoid"});var s=t(a,2);v(s,{category:"message",children:(i,o)=>{d();var m=h();m.nodeValue=`
25
10
25
`,n(i,m)},$$slots:{default:!0}});var l=t(s,2);y(l,{category:"program",children:(i,o)=>{d();var m=bt();d(2),n(i,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var oe=t(ne,2);u(oe,{children:(r,p)=>{var e=wt();d(4),n(r,e)},$$slots:{default:!0}});var Se=t(oe,2);u(Se,{children:(r,p)=>{var e=Ct(),a=t($(e),4);v(a,{category:"ref",children:(s,l)=>{d();var i=h();i.nodeValue=`
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ
infixl:70 " * "   => HMul.hMul
`,n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}}),x(k);var w=t(k,2),se=P(w);u(se,{children:(r,p)=>{var e=Mt();n(r,e)},$$slots:{default:!0}});var le=t(se,2);u(le,{children:(r,p)=>{var e=Nt(),a=t($(e),4);_(a,{lines:"true",get code(){return f},key:"OfNat"});var s=t(a,2);v(s,{category:"message",children:(l,i)=>{d();var o=h();o.nodeValue=`
{ x := 5, y := 0 }
`,n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var de=t(le,2);u(de,{children:(r,p)=>{var e=Lt(),a=t($(e),4);v(a,{category:"ref",children:(o,m)=>{d();var g=h();g.nodeValue=`
class Coe (α : Type) (β : Type) where
  coe : α → β
`,n(o,g)},$$slots:{default:!0}});var s=t(a,2);_(s,{lines:"true",get code(){return f},key:"Coercion"});var l=t(s,2);v(l,{category:"message",children:(o,m)=>{d();var g=h("2");n(o,g)},$$slots:{default:!0}});var i=t(l,2);y(i,{category:"program",children:(o,m)=>{d();var g=h("Lean will automatically chain coercions from smaller coercions.");n(o,g)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var ie=t(de,2);u(ie,{children:(r,p)=>{var e=Vt(),a=t($(e),4);v(a,{category:"ref",children:(s,l)=>{d();var i=h();i.nodeValue=`
class Inhabited (α : Sort u) where
  default : α
`,n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Ae=t(ie,2);u(Ae,{children:(r,p)=>{var e=Et();d(2),n(r,e)},$$slots:{default:!0}}),x(w);var C=t(w,2),ce=P(C);u(ce,{children:(r,p)=>{var e=St();n(r,e)},$$slots:{default:!0}});var ue=t(ce,2);u(ue,{children:(r,p)=>{var e=Ft(),a=t($(e),2);v(a,{category:"ref",children:(l,i)=>{d();var o=h();o.nodeValue="\nclass Functor (f : Type u → Type v) : Type (max (u+1) v) where\n  /-- If `f : α → β` and `x : F α` then `f <$> x : F β`. -/\n  map : {α β : Type u} → (α → β) → f α → f β\n",n(l,o)},$$slots:{default:!0}});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{d();var o=At();d(4),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var pe=t(ue,2);u(pe,{children:(r,p)=>{var e=qt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Pair"}),n(r,e)},$$slots:{default:!0}});var $e=t(pe,2);u($e,{children:(r,p)=>{var e=Dt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Pair Functor"}),n(r,e)},$$slots:{default:!0}});var he=t($e,2);u(he,{children:(r,p)=>{var e=It();d(2),n(r,e)},$$slots:{default:!0}});var ve=t(he,2);u(ve,{children:(r,p)=>{var e=jt(),a=t($(e),2);_(a,{lines:"true",get code(){return f},key:"Unlawful Functor"}),n(r,e)},$$slots:{default:!0}});var Fe=t(ve,2);u(Fe,{children:(r,p)=>{var e=Ut();d(2),n(r,e)},$$slots:{default:!0}}),x(C);var fe=t(C,2),_e=P(fe);u(_e,{children:(r,p)=>{var e=Bt();n(r,e)},$$slots:{default:!0}});var me=t(_e,2);u(me,{children:(r,p)=>{var e=Ot();d(4),n(r,e)},$$slots:{default:!0}});var ye=t(me,2);u(ye,{children:(r,p)=>{var e=Rt(),a=t($(e),4);v(a,{category:"terminal",language:"sh",children:(l,i)=>{d();var o=h("$ lake -h");n(l,o)},$$slots:{default:!0}});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{d();var o=Ht();d(4),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ge=t(ye,2);u(ge,{children:(r,p)=>{var e=zt(),a=t($(e),2);v(a,{category:"terminal",language:"sh",children:(l,i)=>{d();var o=h(`$ lake new MyProject
$ ls MyProject/
Main.lean  MyProject/  MyProject.lean  README.md  lakefile.lean  lean-toolchain`);n(l,o)},$$slots:{default:!0}});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{d();var o=Wt();d(2),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Pe=t(ge,2);u(Pe,{children:(r,p)=>{var e=Qt();d(2),n(r,e)},$$slots:{default:!0}});var xe=t(Pe,2);u(xe,{children:(r,p)=>{var e=Yt(),a=t($(e),2);v(a,{category:"terminal",language:"sh",children:(l,i)=>{d();var o=h(`$ lake build # Builds the project library
$ lake exe myproject # Runs the main executable`);n(l,o)},$$slots:{default:!0}});var s=t(a,2);y(s,{category:"program",children:(l,i)=>{d();var o=Gt();d(2),n(l,o)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Te=t(xe,2);u(Te,{animate:!0,children:(r,p)=>{var e=Jt(),a=t($(e),4);v(a,{language:"toml",lines:"5-8",children:(s,l)=>{d();var i=h(`name = "MyProject"
version = "0.1.0"
defaultTargets = ["myproject"]

[[require]]
name = "aesop"
scope = "leanprover-community"
rev = "v4.35.0"

...`);n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var be=t(Te,2);u(be,{animate:!0,children:(r,p)=>{var e=Kt(),a=t($(e),4);v(a,{category:"terminal",children:(s,l)=>{d();var i=h("$ lake update");n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ke=t(be,2);u(ke,{animate:!0,children:(r,p)=>{var e=Xt(),a=t($(e),4);v(a,{children:(s,l)=>{d();var i=h(`-- Main.lean
import Aesop

def main : IO Unit := do
  ...`);n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var we=t(ke,2);u(we,{children:(r,p)=>{var e=Zt();d(2),n(r,e)},$$slots:{default:!0}});var Ce=t(we,2);u(Ce,{children:(r,p)=>{var e=er(),a=t($(e),4);v(a,{language:"toml",lines:"5-8",children:(s,l)=>{d();var i=h(`name = "MyProject"
version = "0.1.0"
defaultTargets = ["myproject"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"

...`);n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Me=t(Ce,2);u(Me,{children:(r,p)=>{var e=tr(),a=t($(e),4);v(a,{category:"terminal",children:(s,l)=>{d();var i=h(`$ lake update mathlib
$ lake exe cache get
$ lake build`);n(s,i)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var qe=t(Me,2);return u(qe,{children:(r,p)=>{var e=rr();d(2),n(r,e)},$$slots:{default:!0}}),x(fe),n(Ne,L),je(M,"lectureTitle",N),Ie(Le)}export{pr as component};
