import{a as o,f as a,t as $}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as ke,f as c,a as Ae,c as _,s as t,r as x,n as f}from"../chunks/1v7Msf3L.js";import{b as qe}from"../chunks/CcTWKgcm.js";import{i as Re}from"../chunks/Da_Oyc2e.js";import{S as l,C as v,N as g}from"../chunks/Dhrx1ILH.js";import{d as Le,C as m}from"../chunks/CoEJ802k.js";const Me=`import Mathlib

section
--- snippet Clamp
def clamp (n : Nat) : Nat :=
  if n < 10 then
    n
  else
    10
example (x : Nat) (p : x < 10) : clamp x = x :=
  have : (clamp x = x) = (x = x) := congrArg
    (· = x) (dite_eq_left p)
  this ▸ rfl
--- snippet Clamp'
example (x : Nat) (p : x < 10) : clamp x = x := by
  unfold clamp -- Delete and see what happens
  simp [p]
--- end
end

section
--- snippet β-reduction
#reduce (λ x f => f (f x)) 5 (λ y => y * 2)
--- snippet δ-reduction
def x := 5
#reduce x
--- snippet ζ-reduction
#reduce let y := 10; y + y
--- snippet η-expansion
def f (x y : Nat) := x + y
#reduce f (y := 5)
--- snippet ι-reduction
#reduce Nat.rec (motive := λ _ => Nat) 0 (λ n prev => prev + n * n) 4
--- end
end

section
--- snippet Noncomputable
noncomputable def getFactor (n : ℕ) : n ≠ 1 → ℕ := λ _ =>
  let div := Nat.exists_prime_and_dvd ‹n ≠ 1›
  Exists.choose div
--- end
end

section
--- snippet Partial
partial def mystery (x : Nat) : Nat :=
  if x != 10 then
    mystery (x + 1)
  else
    15
--- snippet Factorial
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)
--- snippet Discrete Log
def discrlog : Nat → Nat
  | 0 => 0
  | (s+1) => 1 + discrlog ((s+1) / 2)
--- snippet Ackermann
def ackermann : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ackermann x 1
  | x+1, y+1 => ackermann x (ackermann (x+1) y)
--- snippet Discrete Log Proof
#print discrlog._proof_1
--- snippet termination-by
def arrayMapHelper (f : α → β) (arr : Array α) (soFar : Array β) (i : Nat) : Array β :=
  if inBounds : i < arr.size then
    arrayMapHelper f arr (soFar.push (f arr[i])) (i + 1)
  else soFar
termination_by arr.size - i
--- end
end

section
--- snippet Palindrome
inductive Palindrome : List α → Prop where
  | nil      : Palindrome []
  | single   : (a : α) → Palindrome [a]
  | sandwich : (a : α) → Palindrome as → Palindrome ([a] ++ as ++ [a])
--- snippet Palindrome reverse
theorem palindrome_reverse (h : Palindrome as) : Palindrome as.reverse := by
  induction h with
  | nil => exact Palindrome.nil
  | single a => exact Palindrome.single a
  | sandwich a h ih => simp; exact Palindrome.sandwich _ ih
--- end
end
`;var Ve=a("<h2>Views of a Function</h2>"),We=a(`<h3>Intensionality and Extensionality</h3> <p>There exist two views of functions:</p> <ul><li><b>Extensional</b>: A function is a black-box transformation</li> <li><b>Intensional</b>: A function is a series of steps which generate
			its output</li></ul>`,1),Ce=a(`<code>funext</code> is not an axiom but an implication by the axioms
			which define the quotient type.`,1),Ee=a(`<h3>Function Extensionality</h3> <p>Lean's type system views functions from the <i>extensional</i> point of
		view</p> <!> <!>`,1),De=a("<h3>Clamp Revisited</h3> <!>",1),Ge=a("You can also supply the cue to unfold <code>clamp</code> using <code>simp [clamp, p]</code>.",1),ze=a("<h3>Elimination of If's</h3> <!> <!>",1),Oe=a("<h2>Reduction Rules</h2>"),Ue=a('<h3>λ-calculus</h3> <p>A <b>term</b> in λ-calculus is one of</p> <ol><li>A variable e.g. $x$</li> <li>An abstraction $\\lambda x.M$, where $x$ is a name and $M$ is a term</li> <li>An application $(M\\,N)$, where $M,N$ are terms</li></ol> <aside class="notes">Lambda calculus is the foundation for Lean. It is a notation for anonymous functions.</aside>',1),Be=a('<h3>α-conversion</h3> <p>Renaming a bound variable does not change an expression</p> <p>For this reason, expressions are stored with <b>De Bruijn Index</b> notation in Lean</p> <aside class="notes">Lean does not need alpha conversion since it internally uses De Bruijn indices.</aside>',1),He=a("<h3>β-reduction</h3> <p>A (function) application of an abstraction is equivalent to replacement</p> ",1),_e=a("<h3>β-reduction</h3> ",1),je=a("<h3>β-reduction</h3> <!> <!>",1),Ye=a("<h3>δ-reduction</h3> ",1),Je=a("<h3>δ-reduction</h3> <!> <!>",1),Ke=a("<h3>ζ-reduction</h3> ",1),Qe=a("<h3>ζ-reduction</h3> <!> <!>",1),Xe=a("<h3>η-expansion</h3> ",1),Ze=a("<h3>η-expansion</h3> <!> <!>",1),et=a("<h3>ι-reduction</h3> <p>Application of a recursor on an inductive value reduces to the particular constructor of the inductive</p> <!> <!>",1),tt=a("<h3><code>#reduce</code> vs <code>#eval</code></h3> <ul><li><code>#reduce</code> applies reduction rules. It is relatively expensive.</li> <li><code>#eval</code> compiles the code and runs it.</li></ul>",1),rt=a("<h2>Computability</h2>"),nt=a(`<p>The <code>class inductive</code> keywords uses an underlying sum
			(inductive) type, as opposed to <code>class</code> and a product
			(structure) type.</p>`),ot=a(`<h3>Decidability</h3> <p>The <code>Decidable</code> class carries data about the
		truthhood/falsehood of a proposition.</p> <!> <!>`,1),at=a(`<h3><code>noncomputable</code></h3> <p>This keyword signifies that a value in principle exists, but can't be
		generated by an algorithm</p> <!>`,1),st=a("<h3>Factor</h3> <!> <!>",1),lt=a("<h2>Termination</h2>"),it=a("<h3>The Problem of Non-Termination</h3> <p>Non-termination creates inconsistency in the type system</p> <!>",1),dt=a(`By default, Lean functions are <i>total</i> and return a value for
			every input. Hence non-terminating functions are called <code>partial</code>. What would happen if you use this to circumvent
			the circular proof restriction?`,1),ut=a("<h3>Partial Functions</h3> <p>Marks functions who may not terminate, if their return type is <code>Inhabited</code></p> <!> <!>",1),ct=a("<h3>Structural Recursion</h3> <p>A non-recursive function is generated in the kernel.</p> <!> <!>",1),xe=a("<h3>Well-Founded Recursion</h3> <!>",1),pt=a("<h3>Ackermann Function</h3> <!>",1),ft=a(`<h3>Well-Founded Relation</h3> <p>A <b>well-founded</b> relation $\\prec$ is one which disallows
			infinitely long descending chains of $x_1 \\succ x_2 \\succ \\cdots$. In
			this case $x_1$ is <b>accessible</b></p> <!>`,1),$t=a(`<h3>Examples of Well-Founded Relations</h3> <ul><li>Set membership $\\in$ is well-founded.</li> <li>$\\lceil\\log_2\\,x\\rceil \\lt \\lceil\\log_2 y\\rceil$ on $\\Nat$ is
			well-founded. This supports the discrete logarithm.</li> <li>The dictionary order on $(a,b)$ is well-founded. This supports the
			Ackermann function.</li> <li>Non-example: $\\lt$ on $\\Int$ is not well-founded.</li></ul>`,1),vt=a(`<h3>Exercise</h3> <p>For two functions $f,g: \\Nat \\to \\Nat$,</p> <ul><li>Define $f \\lt g$ if $\\forall x, f(x) \\lt g(x)$. Is $\\lt$
				well-founded?</li> <li>Define $f \\prec g$ if $\\forall x,f(x) \\le g(x)$ and $f \\neq g$. Is
			$\\prec$ well-founded?</li></ul>`,1),ht=a("<h3>Inverse Image</h3> <p>The inverse image of a well-founded relation is well-founded</p> <!>",1),mt=a("<h3>Well-Founded Recursion</h3> <p>Each well-founded recursion call that is not reducible to basic recursors get two proofs</p> <!> <!>",1),_t=a("<h3>Termination</h3> <!>",1),xt=a("<h2>Proofs about Recursive Functions</h2>"),ge=a("<h3>Palindrome</h3> <!>",1),gt=a("<h2>Lawful Monads</h2>"),yt=a("<h3><code>LawfulFunctor</code></h3> <!>",1),Pt=a("<h3><code>Applicative</code></h3> <!>",1),bt=a("<h3><code>LawfulApplicative</code></h3> <!>",1),wt=a("<h3><code>LawfulMonad</code> <!></h3>"),It=a("<h3><code>Iterator</code> and <code>Finite</code></h3> <!>",1),Tt=a(`<code>Iterator</code>-related proofs in the standard library can be
			found in <code>Std.Iterator</code>.`,1),Ft=a("<h3>Proofs involving iteration</h3> <!> <!>",1),St=a('<section data-transition="zoom"><h2></h2></section> <section><!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!></section>',1);function Vt(ye,F){ke(F,!1);const S="Computability and Termination",h=Le(Me);var Pe={lectureTitle:S};Re();var N=St(),y=c(N),be=_(y);be.textContent="Computability and Termination",x(y);var P=t(y,2),k=_(P);l(k,{children:(r,i)=>{var e=Ve();o(r,e)},$$slots:{default:!0}});var A=t(k,2);l(A,{children:(r,i)=>{var e=We();f(4),o(r,e)},$$slots:{default:!0}});var q=t(A,2);l(q,{children:(r,i)=>{var e=Ee(),n=t(c(e),4);v(n,{category:"ref",children:(u,d)=>{f();var p=$();p.nodeValue=`
funext.{u, v} {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ (x : α), f x = g x) : f = g
`,o(u,p)},$$slots:{default:!0}});var s=t(n,2);g(s,{category:"math",children:(u,d)=>{var p=Ce();f(),o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var R=t(q,2);l(R,{children:(r,i)=>{var e=De(),n=t(c(e),2);m(n,{get code(){return h},key:"Clamp"}),o(r,e)},$$slots:{default:!0}});var we=t(R,2);l(we,{children:(r,i)=>{var e=ze(),n=t(c(e),2);m(n,{get code(){return h},key:"Clamp'"});var s=t(n,2);g(s,{category:"math",children:(u,d)=>{f();var p=Ge();f(4),o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}}),x(P);var b=t(P,2),L=_(b);l(L,{children:(r,i)=>{var e=Oe();o(r,e)},$$slots:{default:!0}});var M=t(L,2);l(M,{children:(r,i)=>{var e=Ue();f(6),o(r,e)},$$slots:{default:!0}});var V=t(M,2);l(V,{children:(r,i)=>{var e=Be(),n=t(c(e),3);n.nodeValue=` \\[
			\\lambda x.M \\Reduce_\\alpha \\lambda y.M\\{x/y\\}
		\\] `;var s=t(n,2);s.nodeValue=` \\[
			\\lambda x.\\lambda y.(x\\,y) = \\lambda x.\\lambda y.(1\\,0)
		\\] `,f(),o(r,e)},$$slots:{default:!0}});var W=t(V,2);l(W,{animate:!0,children:(r,i)=>{var e=He(),n=t(c(e),3);n.nodeValue=` \\[
			\\vdash (\\lambda x.M) N \\Reduce_\\beta M\\{x/N\\}
			\\]`,o(r,e)},$$slots:{default:!0}});var C=t(W,2);l(C,{animate:!0,children:(r,i)=>{var e=_e(),n=t(c(e));n.nodeValue=` \\[
			\\begin{aligned}
			(\\lambda x. \\lambda y.x) 0
			&= (\\lambda y.x)\\{x/0\\} \\\\
			&= \\lambda y.0
			\\end{aligned}
		\\]`,o(r,e)},$$slots:{default:!0}});var E=t(C,2);l(E,{animate:!0,children:(r,i)=>{var e=_e(),n=t(c(e));n.nodeValue=` \\[
			E[\\Gamma] \\vdash (\\lambda x.M) N \\Reduce_\\beta M\\{x/N\\}
			\\]`,o(r,e)},$$slots:{default:!0}});var D=t(E,2);l(D,{animate:!0,children:(r,i)=>{var e=je(),n=t(c(e),2);m(n,{get code(){return h},key:"β-reduction"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$("20");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var G=t(D,2);l(G,{animate:!0,children:(r,i)=>{var e=Ye(),n=t(c(e));n.nodeValue=` 
		\\[
			\\frac{
				(x := t : T) \\in \\Gamma \\text{ or } (x := t : T) \\in E
			}{
				E[\\Gamma] \\vdash x \\Reduce_\\delta t
			}
			\\]
		`,o(r,e)},$$slots:{default:!0}});var z=t(G,2);l(z,{animate:!0,children:(r,i)=>{var e=Je(),n=t(c(e),2);m(n,{get code(){return h},key:"δ-reduction"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$("5");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var O=t(z,2);l(O,{animate:!0,children:(r,i)=>{var e=Ke(),n=t(c(e));n.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash u: U \\quad
				E[\\Gamma :: (x := u : U)] \\vdash t : T
			}{
				E[\\Gamma] \\vdash \\Let x := u : U \\In t \\Reduce_\\zeta t\\{x/u\\}
			}
			\\]
		`,o(r,e)},$$slots:{default:!0}});var U=t(O,2);l(U,{animate:!0,children:(r,i)=>{var e=Qe(),n=t(c(e),2);m(n,{get code(){return h},key:"ζ-reduction"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$("20");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var B=t(U,2);l(B,{animate:!0,children:(r,i)=>{var e=Xe(),n=t(c(e));n.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash t : (\\forall x:T, U)
			}{
				E[\\Gamma] \\vdash t \\triangleleft_\\eta (\\lambda x: T. t\\,x)
			}
			\\]
		`,o(r,e)},$$slots:{default:!0}});var H=t(B,2);l(H,{animate:!0,children:(r,i)=>{var e=Ze(),n=t(c(e),2);m(n,{get code(){return h},key:"η-expansion"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$("fun x => x.succ.succ.succ.succ.succ");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var j=t(H,2);l(j,{animate:!0,children:(r,i)=>{var e=et(),n=t(c(e),4);m(n,{get code(){return h},key:"ι-reduction"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$("14");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Ie=t(j,2);l(Ie,{children:(r,i)=>{var e=tt();f(2),o(r,e)},$$slots:{default:!0}}),x(b);var w=t(b,2),Y=_(w);l(Y,{children:(r,i)=>{var e=rt();o(r,e)},$$slots:{default:!0}});var J=t(Y,2);l(J,{children:(r,i)=>{var e=ot(),n=t(c(e),4);v(n,{category:"ref",children:(u,d)=>{f();var p=$();p.nodeValue=`
class inductive Decidable (p : Prop) where
  | isFalse (h : Not p) : Decidable p
  | isTrue (h : p) : Decidable p
`,o(u,p)},$$slots:{default:!0}});var s=t(n,2);g(s,{category:"program",children:(u,d)=>{var p=nt();o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var K=t(J,2);l(K,{children:(r,i)=>{var e=at(),n=t(c(e),4);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
axiom Classical.choice {α : Sort u} : Nonempty α → α
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Te=t(K,2);l(Te,{children:(r,i)=>{var e=st(),n=t(c(e),2);m(n,{get code(){return h},key:"Noncomputable"});var s=t(n,2);g(s,{category:"program",children:(u,d)=>{f();var p=$("Prime factoring remains a computationally difficult problem.");o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}}),x(w);var I=t(w,2),Q=_(I);l(Q,{children:(r,i)=>{var e=lt();o(r,e)},$$slots:{default:!0}});var X=t(Q,2);l(X,{children:(r,i)=>{var e=it(),n=t(c(e),4);v(n,{category:"example",children:(s,u)=>{f();var d=$("theorem circular (p : Prop) : p := circular p");o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Z=t(X,2);l(Z,{animate:!0,children:(r,i)=>{var e=ut(),n=t(c(e),4);m(n,{get code(){return h},key:"Partial"});var s=t(n,2);g(s,{category:"math",children:(u,d)=>{f();var p=dt();f(4),o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var ee=t(Z,2);l(ee,{children:(r,i)=>{var e=ct(),n=t(c(e),4);m(n,{get code(){return h},key:"Factorial"});var s=t(n,2);g(s,{category:"math",children:(u,d)=>{f();var p=$(`The non-recursive version is only generated for proof purposes! The
			compiled code follows what is written.`);o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var te=t(ee,2);l(te,{children:(r,i)=>{var e=xe(),n=t(c(e),2);m(n,{get code(){return h},key:"Discrete Log"}),o(r,e)},$$slots:{default:!0}});var re=t(te,2);l(re,{children:(r,i)=>{var e=pt(),n=t(c(e),2);m(n,{get code(){return h},key:"Ackermann"}),o(r,e)},$$slots:{default:!0}});var ne=t(re,2);l(ne,{children:(r,i)=>{var e=ft(),n=t(c(e),4);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
-- Init/WF.lean
inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x
inductive WellFounded {α : Sort u} (r : α → α → Prop) : Prop where
  | intro (h : ∀ a, Acc r a) : WellFounded r
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var oe=t(ne,2);l(oe,{children:(r,i)=>{var e=$t();f(2),o(r,e)},$$slots:{default:!0}});var ae=t(oe,2);l(ae,{children:(r,i)=>{var e=vt();f(4),o(r,e)},$$slots:{default:!0}});var se=t(ae,2);l(se,{children:(r,i)=>{var e=ht(),n=t(c(e),4);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class WellFoundedRelation (α : Sort u) where
  rel : α → α → Prop
  wf  : WellFounded rel
@[reducible] def invImage (f : α → β) (h : WellFoundedRelation β) : WellFoundedRelation α where
  rel := InvImage h.rel f
  wf  := InvImage.wf f h.wf
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var le=t(se,2);l(le,{children:(r,i)=>{var e=mt(),n=t(c(e),4);m(n,{get code(){return h},key:"Discrete Log Proof"});var s=t(n,2);v(s,{category:"message",children:(u,d)=>{f();var p=$();p.nodeValue=`
theorem discrlog.proof_1 : WellFounded (invImage (fun x => x) instWellFoundedRelationOfSizeOf).1 :=
(invImage (fun x => x) instWellFoundedRelationOfSizeOf).2
discrlog.proof_2 (n : ℕ) : (invImage (fun x => x) instWellFoundedRelationOfSizeOf).1 ((n + 1) / 2) n.succ
`,o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var ie=t(le,2);l(ie,{children:(r,i)=>{var e=xe(),n=t(c(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class WellFoundedRelation (α : Sort u) where
  rel : α → α → Prop
  wf  : WellFounded rel
@[reducible] def invImage (f : α → β) (h : WellFoundedRelation β) : WellFoundedRelation α where
  rel := InvImage h.rel f
  wf  := InvImage.wf f h.wf
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Fe=t(ie,2);l(Fe,{children:(r,i)=>{var e=_t(),n=t(c(e),2);m(n,{get code(){return h},key:"termination-by"}),o(r,e)},$$slots:{default:!0}}),x(I);var T=t(I,2),de=_(T);l(de,{children:(r,i)=>{var e=xt();o(r,e)},$$slots:{default:!0}});var ue=t(de,2);l(ue,{animate:!0,children:(r,i)=>{var e=ge(),n=t(c(e),2);m(n,{get code(){return h},key:"Palindrome"}),o(r,e)},$$slots:{default:!0}});var Se=t(ue,2);l(Se,{animate:!0,children:(r,i)=>{var e=ge(),n=t(c(e),2);m(n,{get code(){return h},key:"Palindrome reverse"}),o(r,e)},$$slots:{default:!0}}),x(T);var ce=t(T,2),pe=_(ce);l(pe,{children:(r,i)=>{var e=gt();o(r,e)},$$slots:{default:!0}});var fe=t(pe,2);l(fe,{children:(r,i)=>{var e=yt(),n=t(c(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class LawfulFunctor (f : Type u → Type v) [Functor f] : Prop where
  /--
  The mapConst implementation is equivalent to the default implementation.
  -/
  map_const          : (Functor.mapConst : α → f β → f α) = Functor.map ∘ const β
  /--
  The map implementation preserves identity.
  -/
  id_map   (x : f α) : id <$> x = x
  /--
  The map implementation preserves function composition.
  -/
  comp_map (g : α → β) (h : β → γ) (x : f α) : (h ∘ g) <$> x = h <$> g <$> x

`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var $e=t(fe,2);l($e,{children:(r,i)=>{var e=Pt(),n=t(c(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class Pure (f : Type u → Type v) where
  /--
  An action that does nothing and returns.
  -/
  pure {α : Type u} : α → f α
class Seq (f : Type u → Type v) : Type (max (u+1) v) where
  /--
  The implementation of the <*> operator.
  -/
  seq : {α β : Type u} → f (α → β) → (Unit → f α) → f β
class Applicative (f : Type u → Type v) extends Functor f, Pure f, Seq f, SeqLeft f, SeqRight f where
  map      := fun x y => Seq.seq (pure x) fun _ => y
  seqLeft  := fun a b => Seq.seq (Functor.map (Function.const _) a) b
  seqRight := fun a b => Seq.seq (Functor.map (Function.const _ id) a) b
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var ve=t($e,2);l(ve,{children:(r,i)=>{var e=bt(),n=t(c(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class LawfulApplicative (f : Type u → Type v) [Applicative f] : Prop extends LawfulFunctor f where
  seqLeft_eq  (x : f α) (y : f β)     : x <* y = const β <$> x <*> y
  seqRight_eq (x : f α) (y : f β)     : x *> y = const α id <$> x <*> y
  pure_seq    (g : α → β) (x : f α)   : pure g <*> x = g <$> x
  map_pure    (g : α → β) (x : α)     : g <$> (pure x : f α) = pure (g x)
  seq_pure    {α β : Type u} (g : f (α → β)) (x : α) : g <*> pure x = (fun h => h x) <$> g
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var he=t(ve,2);l(he,{children:(r,i)=>{var e=wt(),n=t(_(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class LawfulMonad (m : Type u → Type v) [Monad m] : Prop extends LawfulApplicative m where
  bind_pure_comp (f : α → β) (x : m α) : x >>= (fun a => pure (f a)) = f <$> x
  bind_map       {α β : Type u} (f : m (α → β)) (x : m α) : f >>= (. <$> x) = f <*> x
  pure_bind      (x : α) (f : α → m β) : pure x >>= f = f x
  bind_assoc     (x : m α) (f : α → m β) (g : β → m γ) : x >>= f >>= g = x >>= fun x => f x >>= g
  map_pure g x    := (by rw [← bind_pure_comp, pure_bind])
  seq_pure g x    := (by rw [← bind_map]; simp [map_pure, bind_pure_comp])
  seq_assoc x g h := (by simp [← bind_pure_comp, ← bind_map, bind_assoc, pure_bind])
`,o(s,d)},$$slots:{default:!0}}),x(e),o(r,e)},$$slots:{default:!0}});var me=t(he,2);l(me,{children:(r,i)=>{var e=It(),n=t(c(e),2);v(n,{category:"ref",children:(s,u)=>{f();var d=$();d.nodeValue=`
class Iterator (α : Type w) (m : Type w → Type w') (β : outParam (Type w)) where
  IsPlausibleStep : IterM (α := α) m β → IterStep (IterM (α := α) m β) β → Prop
  step : (it : IterM (α := α) m β) → m (Shrink <| PlausibleIterStep <| IsPlausibleStep it)
class Iterators.Finite (α : Type w) (m : Type w → Type w') {β : Type w} [Iterator α m β] : Prop where
  wf : WellFounded (IterM.IsPlausibleSuccessorOf (α := α) (m := m))
`,o(s,d)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Ne=t(me,2);return l(Ne,{children:(r,i)=>{var e=Ft(),n=t(c(e),2);v(n,{category:"ref",lines:"1|2|3-7|8",children:(u,d)=>{f();var p=$();p.nodeValue=`
def Iter.inductSteps {α β} [Iterator α Id β] [Finite α Id]
  (motive : Iter (α := α) β → Sort x)
  (step : (it : Iter (α := α) β) →
    (ih_yield : ∀ {it' : Iter (α := α) β} {out : β},
      it.IsPlausibleStep (.yield it' out) → motive it') →
    (ih_skip : ∀ {it' : Iter (α := α) β}, it.IsPlausibleStep (.skip it') → motive it') →
    motive it)
  (it : Iter (α := α) β) : motive it :=
  step it
    (fun {it' _} _ => inductSteps motive step it')
    (fun {it'} _ => inductSteps motive step it')
termination_by it.finitelyManySteps
`,o(u,p)},$$slots:{default:!0}});var s=t(n,2);g(s,{category:"math",children:(u,d)=>{var p=Tt();f(3),o(u,p)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}}),x(ce),o(ye,N),qe(F,"lectureTitle",S),Ae(Pe)}export{Vt as component};
