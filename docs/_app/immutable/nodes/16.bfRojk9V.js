import{a,f as l,t as $}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as Ye,f as h,a as Je,c as y,s as t,n as i,r as x}from"../chunks/1v7Msf3L.js";import{b as Ke}from"../chunks/CcTWKgcm.js";import{i as Qe}from"../chunks/Da_Oyc2e.js";import{S as d,C as m,N as g}from"../chunks/Dhrx1ILH.js";import{A as b}from"../chunks/Cy-fJMxu.js";import{d as Ze,C as _}from"../chunks/CoEJ802k.js";const et=`--- snippet Prod
#check Nat → Type
--- snippet Lam
#check (λ (x : Nat) => x + 2)
--- snippet App
#check (λ (z : String) => z ++ z) "a"
--- snippet Trivial
example (p : Prop) (h : p) : p := h
--- snippet Proof
#check And.intro
example (p : Prop) (h : p) : p ∧ p :=
  And.intro h h
--- snippet Modus Ponens
example (p q : Prop) (h : p → q) (hp : p) : q := sorry
--- snippet Have
example (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (p ∧ q) :=
  have hOr := And.intro hp hq
  And.intro hOr hOr
--- end

section
--- snippet Chain 1
example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  λ h₁ h₂ hp => h₂ (h₁ hp)
--- snippet Chain 2
example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  λ h₁ h₂ hp =>
    show r from (h₂ ∘ h₁) hp
--- snippet And.comm
example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
--- snippet False
example : p ∨ False → p
  | .inl hp => hp
  | .inr hf => hf.elim
--- snippet Classical
open Classical
#check em
#check absurd
--- snippet DNE
example (h: ¬¬p) : p :=
  match em p with
  | .inl hp => hp
  | .inr hnp => absurd hnp h
--- snippet DNE'
example (h: ¬¬p) : p :=
  Or.elim (em p)
    id
    (λ hnp ↦ absurd hnp h)
#check Or.elim
--- snippet Contrapositive
example (p q : Prop) : (p → q) → ¬q → ¬p :=
  λ hpq hnq hp => absurd (hpq hp) hnq
--- end

--- snippet Bool.casesOn
#eval Bool.casesOn (motive := λ _ => Nat) false 1 2
#eval Bool.casesOn (motive := λ _ => Nat) true 1 2
--- snippet Dependent type motive
#eval Bool.casesOn (motive := λ b => if b then String else Nat) false (5 : Nat) "a"
--- snippet Match Implementation
set_option pp.match false
#print f.match_1
--- snippet Triangle
def tri : Nat → Nat := Nat.rec
  (zero := 0)
  (succ := λ n prev => n + prev)
#eval tri 5
--- end

--- snippet FixedArray
inductive FixedArray (α : Type u) : Nat → Type (u + 1) where
  | nil : FixedArray α 0
  | cons : α → FixedArray α n → FixedArray α (n + 1)
--- snippet FixedArray sum
def FixedArray.sum { n : Nat } : FixedArray Nat n → Nat
  | .nil => 0
  | .cons head tail => head + tail.sum
#print FixedArray.sum
--- snippet Even-Odd List
inductive EvenOddList (α : Type u) : Bool → Type u where
  | nil : EvenOddList α true
  | cons : α → EvenOddList α isEven → EvenOddList α (not isEven)
example : EvenOddList String true :=
  .cons "a" (.cons "b" .nil)
--- snippet Invalid Recursive Parameter
inductive Bad (α : Type u) : Type (u + 2) where
  | intro
  | mult (x : Bad α) (y : Bad (List α))
--- snippet Type as Index
inductive Good : α → Type (u + 2) where
  | intro : Good α
  | mult : (x : Good α) → (y : Good (List α)) → Good α
--- end
`;var tt=l("<h2>Typed λ-calculus and CIC</h2>"),rt=l(`<h3>Terms</h3> <p>A <b>term</b> is one of (<a href="https://coq.inria.fr/doc/V8.11.1/refman/language/cic.html">Coq
			CIC Reference</a>)</p> <ol><li>A variable or constant</li> <li>An abstraction $\\lambda x: T.M$, where $x$ is a name and $T,M$ are terms</li> <li>An application $(M\\,N)$, where $M,N$ are terms</li> <li>A <b>sort</b>: $\\Sort(i)$, with $\\Type(i) := \\Sort(i+1)$</li> <li>A product $\\forall x: T.M$, where $x$ is a name and $T,M$ are terms</li> <li></li></ol>`,1),ot=l(`<h3>Type Inference Rules</h3> <ul><li>Every <i>term</i> $x$ has a <b>type</b> $T$ within a context
				$E[\\Gamma]$. Written as $E[\\Gamma] \\vdash x: T$</li> <li>The type is defined by a set of <b>inference rules</b></li> <li>If a term cannot be typed, it is <b>invalid</b></li> <li>Some rules define whether an environment is <b>well-typed</b>, written as $\\WF(E)[\\Gamma]$</li></ul> <aside class="notes">If you read any Type Theory paper you'll see these inference rules.</aside>`,1),at=l(`<h3>Context</h3> <ul><li>An <b>assumption</b> is a variable $x: T$ whose value is opaque</li> <li>A <b>definition</b> is a variable $x=t: T$ whose value $t$ is visible</li> <li>A <b>declaration</b> is either an assumption or a definition</li> <li>A <b>local context</b> $\\Gamma$ is a list of <i>local
				assumption</i>s or <i>local definitions</i></li> <li>A <b>global context</b> $E$ is a list of <i>global
				assumption</i>s or <i>global definitions</i></li></ul> <aside class="notes">The well-formedness rules prevent circular definitions.</aside>`,1),nt=l("<h3>Rule: Well-formedness</h3> <!> <!>",1),st=l("<h3>Rule: Global-Assumption/Definition</h3> ",1),lt=l("<h3>Rule: Local-Assumption/Definition</h3> ",1),it=l("<h3>Rule: Type</h3> <!> <!>",1),dt=l("<h3>Rule: Var</h3> ",1),ct=l("<h3>Rule: Const</h3> ",1),ut=l(`<h3>Rule: Prod</h3> <aside class="notes">The case for $U = \\Sort(0)$ is given later. This rule is required to
			avoid Girard's Paradox.</aside>`,1),vt=l("<h3>Example: Prod</h3> <!> <!>",1),ht=l("<h3>Rule: Lam</h3> ",1),pt=l("<h3>Example: Lam</h3> <!> <!>",1),$t=l("<h3>Rule: App</h3> ",1),mt=l("<h3>Example: App</h3> <!> <!>",1),ft=l("<h3>Rule: Let</h3> ",1),_t=l("<h2>Proposition</h2>"),gt=l("Use <code>variable</code> to create a declaration in the global context.",1),yt=l('<h3>Proposition Type</h3> <p>$\\Prop$ is a special type. It is equivalent to $\\Sort(0)$</p> <!> <!> <!> <aside class="notes">A proposition is something you are trying to prove.</aside>',1),xt=l(`A central theme of CIC is that the <i>inhabitation</i> (whether a value
			of such type exists) of a type has important logical implications.`,1),Pt=l(`<h3>Proofs</h3> <p>If $p$ is a proposition, a <b>proof</b> or <b>witness</b> of $p$ is a
		value $h: p$</p> <!>`,1),bt=l("<h3>The Trivial Proof</h3> <p>Below is a proof of $\\forall (p: \\Prop), p \\to p$</p> <!>",1),Tt=l('The <code>section</code> keyword restricts the scope of a variable. <a href="https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/#--tech-term-predicative">Lean Reference Manual on Predicativity</a>',1),Et=l("<h3>Predicativity</h3> <!> <!> <!>",1),At=l("<h3>Rule: Prod-Prop</h3> ",1),kt=l(`<code>example</code> is like <code>def</code>, but it only performs
			type checks. <code>theorem</code> or <code>lemma</code> replaces <code>def</code> for propositions.`,1),wt=l("<h3>Example</h3> <!> <!> <!>",1),Nt=l("<code>sorry</code> is a placeholder for a value that you want to write later.",1),Ct=l("<h3>Exercise</h3> <p>Prove the Modus ponens rule</p> <!> <!>",1),qt=l(`The <code>have</code> keyword is a convenient tool for inhabitation. It
			is for cases where the value of a variable is not important and only
			its type is required.`,1),Ot=l("<h3>Example</h3> <!> <!>",1),It=l("<h2>Propositional Logic</h2>"),Ft=l("<h3>Chain</h3> <!>",1),St=l("Use <code>show T from x</code> to explicitly write out the type of the final proof term $T$.",1),Lt=l("<h3>Chain</h3> <!> <!>",1),Gt=l("<h3>Commutativity of And</h3> <!>",1),Vt=l("The <code>False</code> type has no constructor.",1),Rt=l("<h3><code>False</code></h3> <!> <!>",1),Bt=l("<h3>Exercise</h3> <p>Use <code>False.elim</code> to derive an absurd proposition from <code>False</code>. What is the type of <code>False.rec</code>?</p> <!>",1),Mt=l("<h3>Iff</h3> <!>",1),Wt=l(`Axiom of Choice implies Law of Excluded Middle via <a href="https://en.wikipedia.org/wiki/Diaconescu%27s_theorem">Diaconescu's
			Theorem</a>.`,1),Ut=l(`<h3>Constructivism</h3> <p>The logical types <code>And</code> and <code>Or</code>, etc. are <b>constructive</b>. Classical logic introduces two axioms which are not constructive</p> <ul><li><b>Law of Excluded Middle</b>: $\\forall p:\\Prop. p \\lor \\neg p$</li> <li><b>Axiom of Choice</b>: An element can be extracted out of any non-empty set <!></li></ul> <!> <aside class="notes">Before the 18th century, mathematics is largely constructive. A proof
			consists of an algorithm which to builds the witness of the proof. As
			mathematics became more complex, mathematicians had to reason about
			objects in a non-constructive way.</aside>`,1),Dt=l("<h3>Classical Reasoning</h3> <!> <!>",1),zt=l("<h3>Double Negation Elimination</h3> <!>",1),jt=l("<code>id</code> is the identity function.",1),Xt=l("<h3>Double Negation Elimination</h3> <!> <!> <!>",1),Ht=l("<code>¬<code>(</code>\\n</code>) is the <code>Not</code> operator.",1),Yt=l("<h3>Contrapositive</h3> <p>$\\neg p$ is equivalent to $p \\to \\False$, and is defined as such</p> <!> <!>",1),Jt=l("<h2>Recursors</h2>"),Kt=l("<h3>Constructor and Destructor</h3> <p>Structure</p> <!>",1),Qt=l("<h3>Destruction of Inductives</h3> <p>Where is the destructor of inductives?</p> <!>",1),Zt=l(`<h3>Recursor</h3> <p><code>if</code> and <code>match</code> expressions are
			represented with automatically-generated recursors. Automatically
			generated recursors are suffixed with <code>.rec</code>, <code>.recOn</code>, or <code>.casesOn</code></p> <!> which has the recursor type <!>`,1),er=l(`Multiple recursors can exist for the same type, and you can even define
			your own recursor. Some recursors are not evaluable like <code>Bool.rec</code>.`,1),tr=l("<h3>Recursor</h3> <!> <!> <!>",1),rr=l(`<h3>Recursor</h3> <p>The branches of a recursor are called <b>minor premises</b>. The value
		being destructed is called the <b>major premise</b>.</p> <!>`,1),or=l(`<h3>The Motive</h3> <p>The recursor is a <i>dependent type function</i>. Its result type is
		dependent on the <i>motive</i> argument.</p> <!> <!>`,1),ar=l("<h3>Implementation of Match</h3> <!> <!>",1),nr=l("<h3>Recursor of Structures</h3> <!> <!>",1),sr=l(`There is currently a bug in Lean's compiler that prevents code
			generation of recursive recursors. In these cases, use the <code>match</code> syntax.`,1),lr=l("<h3>Recursor of <code>Nat</code></h3> <!> <!>",1),ir=l("<h3>Exercise</h3> <p>What is the difference between <code>Nat.rec</code> and <code>Nat.casesAuxOn</code>?</p>",1),dr=l("<h3>Example: Triangle Numbers</h3> <!> <!>",1),cr=l(`<h3>Exercise</h3> <p>What does the recursor look like for an inductive type with no
		cases?</p>`,1),ur=l(`<h3>Conclusion</h3> <p><code>if</code> and <code>match</code> expressions are not elementary,
		but are constructed out of recursors. Recursors do not exist in compiled code.</p>`,1),vr=l("<h2>Inductive Families</h2>"),hr=l("<h3>Recursor of <code>Option</code></h3> <!>",1),pr=l(`<h3>Inductive Families</h3> <p>An <b>inductive family</b> takes <i>index</i> arguments and may refer
		to itself by a different index. This polymorphic array encodes the length
		in its type signature.</p> <!>`,1),$r=l(`<h3>Inductive Families</h3> <p>An <b>inductive family</b> takes <i>index</i> arguments and may refer
		to itself by a different index</p> <!>`,1),mr=l("<h3>Recursor of Inductive Families</h3> <!>",1),fr=l("<h3>Matching on Inductive Families</h3> <!>",1),Le=l("<h3>Recursor of <code>EvenOddList</code></h3> <!>",1),Ge=l("<h3>Parameters vs. Indices</h3> <p>Parameters must be fixed in recursive references to the same type</p> <!>",1),_r=l(`<section data-transition="zoom"><h2></h2> <aside class="notes">Programs and proofs are closely related. In this lecture we will see how
		Lean does proofs.</aside></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section>`,1);function kr(Ve,N){Ye(N,!1);const C="Calculus of Inductive Constructions",Re="grey",Be="slategrey",Me="slategrey",f=Ze(et);var We={lectureTitle:C};Qe();var q=_r(),T=h(q),Ue=y(T);Ue.textContent="Calculus of Inductive Constructions",i(2),x(T);var E=t(T,2),O=y(E);d(O,{children:(o,c)=>{var e=tt();a(o,e)},$$slots:{default:!0}});var I=t(O,2);d(I,{children:(o,c)=>{var e=rt(),r=t(h(e),4),s=t(y(r),10);s.textContent="A let-in expression $\\Let\\,x := t : T \\In M$, where $t,T,M$ are terms",x(r),a(o,e)},$$slots:{default:!0}});var F=t(I,2);d(F,{children:(o,c)=>{var e=ot();i(4),a(o,e)},$$slots:{default:!0}});var S=t(F,2);d(S,{children:(o,c)=>{var e=at();i(4),a(o,e)},$$slots:{default:!0}});var L=t(S,2);d(L,{children:(o,c)=>{var e=nt(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{}
			{\\WF(\\htmlId{empty_env}{[]})\\htmlId{empty_lctx}{[]}}
			\\]
		 `;var s=t(r);b(s,{target:"empty_env",color:Re,below:!0,left:!0,children:(n,v)=>{i();var p=$("Environment");a(n,p)},$$slots:{default:!0}});var u=t(s,2);b(u,{target:"empty_lctx",color:Me,below:!0,left:!1,children:(n,v)=>{i();var p=$("Local Context");a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var G=t(L,2);d(G,{children:(o,c)=>{var e=st(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{E[] \\vdash T : \\Sort(i) \\quad x \\not\\in E}
			{\\WF(E; (x : T))[]}
			\\]
		
		
		\\[
			\\frac{E[] \\vdash t : T \\quad x \\not\\in E}
			{\\WF(E; (x := t : T))[]}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var V=t(G,2);d(V,{children:(o,c)=>{var e=lt(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{E[\\Gamma] \\vdash T : \\Sort(i) \\quad x \\not\\in \\Gamma}
			{\\WF(E)[\\Gamma :: (x : T)]}
			\\]
		
		
		\\[
			\\frac{E[\\Gamma] \\vdash t : T \\quad x \\not\\in \\Gamma}
			{\\WF(E)[\\Gamma :: (x := t : T)]}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var R=t(V,2);d(R,{children:(o,c)=>{var e=it(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{}
			{\\htmlId{type_env}{E[\\Gamma]} \\vdash \\htmlId{type_t}{\\Sort(i) : \\Sort(i+1)}}
			\\]
		 `;var s=t(r);b(s,{target:"type_env",color:Be,below:!0,left:!0,children:(n,v)=>{i();var p=$("Context");a(n,p)},$$slots:{default:!0}});var u=t(s,2);b(u,{target:"type_t",color:"seagreen",below:!0,left:!1,children:(n,v)=>{i();var p=$("Inference Result");a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var B=t(R,2);d(B,{children:(o,c)=>{var e=dt(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				(x: T) \\in \\htmlId{context}{\\Gamma} \\text{ or }
				(x = v: T) \\in \\Gamma
			}
			{\\htmlId{inference}{E[\\Gamma] \\vdash x : T}}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var M=t(B,2);d(M,{children:(o,c)=>{var e=ct(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				(c: T) \\in E \\text{ or }
				(c = v: T) \\in E
			}
			{E[\\Gamma] \\vdash c : T}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var W=t(M,2);d(W,{children:(o,c)=>{var e=ut(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash T: \\Sort(i),
				E[\\Gamma :: (x : T)] \\vdash U: \\Sort(j+1)
			}
			{E[\\Gamma] \\vdash (\\forall x:T, U) : \\Sort(\\max(i, j+1)) }
			\\]
		 `,i(),a(o,e)},$$slots:{default:!0}});var U=t(W,2);d(U,{children:(o,c)=>{var e=vt(),r=t(h(e),2);_(r,{get code(){return f},key:"Prod"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$("Nat → Type : Type 1");a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var D=t(U,2);d(D,{children:(o,c)=>{var e=ht(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash (\\forall x:T, U) : \\Sort(i) \\quad
				E[\\Gamma :: (x : T)] \\vdash t: U
			}
			{E[\\Gamma] \\vdash (\\lambda x:T, t) : (\\forall x:T, U)}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var z=t(D,2);d(z,{children:(o,c)=>{var e=pt(),r=t(h(e),2);_(r,{get code(){return f},key:"Lam"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$("fun x => x + 2 : Nat → Nat");a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var j=t(z,2);d(j,{children:(o,c)=>{var e=$t(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash f : (\\forall x:T, U) \\quad
				E[\\Gamma] \\vdash t: T
			}{
				E[\\Gamma] \\vdash (f\\,t) : (U\\{x/t\\})
			}
			\\]
		`,a(o,e)},$$slots:{default:!0}});var X=t(j,2);d(X,{children:(o,c)=>{var e=mt(),r=t(h(e),2);_(r,{get code(){return f},key:"App"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$('(fun z => z ++ z) "a" : String');a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var De=t(X,2);d(De,{children:(o,c)=>{var e=ft(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash t: T \\quad
				E[\\Gamma :: (x := t : T)] \\vdash u : U
			}{
				E[\\Gamma] \\vdash (\\Let x := t : T \\In u): U\\{x/t\\}
			}
			\\]
		`,a(o,e)},$$slots:{default:!0}}),x(E);var A=t(E,2),H=y(A);d(H,{children:(o,c)=>{var e=_t();a(o,e)},$$slots:{default:!0}});var Y=t(H,2);d(Y,{children:(o,c)=>{var e=yt(),r=t(h(e),4);m(r,{children:(n,v)=>{i();var p=$(`variable (p : Prop)
#check 2 = 2
#check (2 = 2) = p`);a(n,p)},$$slots:{default:!0}});var s=t(r,2);m(s,{category:"message",children:(n,v)=>{i();var p=$(`Prop
Prop`);a(n,p)},$$slots:{default:!0}});var u=t(s,2);g(u,{children:(n,v)=>{i();var p=gt();i(2),a(n,p)},$$slots:{default:!0}}),i(2),a(o,e)},$$slots:{default:!0}});var J=t(Y,2);d(J,{children:(o,c)=>{var e=Pt(),r=t(h(e),4);g(r,{category:"math",children:(s,u)=>{i();var n=xt();i(2),a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var K=t(J,2);d(K,{children:(o,c)=>{var e=bt(),r=t(h(e),4);_(r,{get code(){return f},key:"Trivial"}),a(o,e)},$$slots:{default:!0}});var Q=t(K,2);d(Q,{children:(o,c)=>{var e=Et(),r=t(h(e),2);m(r,{lines:"2-3",children:(n,v)=>{i();var p=$(`section
	variable (p : Prop)
	#check fun (x : Nat) -> x.isPrime -- this is predicate
	#check Nat -> Prop -- this is a type of predicates
end`);a(n,p)},$$slots:{default:!0}});var s=t(r,2);m(s,{category:"message",children:(n,v)=>{i();var p=$("Prop");a(n,p)},$$slots:{default:!0}});var u=t(s,2);g(u,{category:"program",children:(n,v)=>{i();var p=Tt();i(3),a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Z=t(Q,2);d(Z,{children:(o,c)=>{var e=At(),r=t(h(e));r.nodeValue=` 
		\\[
			\\frac{
				E[\\Gamma] \\vdash T: \\Sort(i) \\quad
				E[\\Gamma :: (x : T)] \\vdash U: \\Prop
			}{
				E[\\Gamma] \\vdash (\\forall x:T, U) : \\Prop
			}
		\\]
		`,a(o,e)},$$slots:{default:!0}});var ee=t(Z,2);d(ee,{animate:!0,children:(o,c)=>{var e=wt(),r=t(h(e),2);_(r,{get code(){return f},key:"Proof"});var s=t(r,2);m(s,{category:"message",children:(n,v)=>{i();var p=$();p.nodeValue=`
			And.intro {a b : Prop} (left : a) (right : b) : a ∧ b
			`,a(n,p)},$$slots:{default:!0}});var u=t(s,2);g(u,{category:"math",children:(n,v)=>{var p=kt();i(9),a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var te=t(ee,2);d(te,{children:(o,c)=>{var e=Ct(),r=t(h(e),4);_(r,{get code(){return f},key:"Modus Ponens"});var s=t(r,2);g(s,{category:"math",children:(u,n)=>{var v=Nt();i(),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ze=t(te,2);d(ze,{animate:!0,children:(o,c)=>{var e=Ot(),r=t(h(e),2);_(r,{get code(){return f},key:"Have"});var s=t(r,2);g(s,{category:"math",children:(u,n)=>{i();var v=qt();i(2),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}}),x(A);var k=t(A,2),re=y(k);d(re,{children:(o,c)=>{var e=It();a(o,e)},$$slots:{default:!0}});var oe=t(re,2);d(oe,{animate:!0,children:(o,c)=>{var e=Ft(),r=t(h(e),2);_(r,{get code(){return f},key:"Chain 1",id:"proof-chain"}),a(o,e)},$$slots:{default:!0}});var ae=t(oe,2);d(ae,{animate:!0,children:(o,c)=>{var e=Lt(),r=t(h(e),2);_(r,{get code(){return f},key:"Chain 2",id:"proof-chain"});var s=t(r,2);g(s,{category:"math",fragment:!0,children:(u,n)=>{i();var v=St();i(2),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ne=t(ae,2);d(ne,{children:(o,c)=>{var e=Gt(),r=t(h(e),2);_(r,{get code(){return f},key:"And.comm"}),a(o,e)},$$slots:{default:!0}});var se=t(ne,2);d(se,{children:(o,c)=>{var e=Rt(),r=t(h(e),2);_(r,{get code(){return f},key:"False"});var s=t(r,2);g(s,{category:"program",children:(u,n)=>{i();var v=Vt();i(2),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var le=t(se,2);d(le,{children:(o,c)=>{var e=Bt(),r=t(h(e),4);m(r,{category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
def False.elim {C : Sort u} (h : False) : C :=
  h.rec
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ie=t(le,2);d(ie,{animate:!0,id:"dne",children:(o,c)=>{var e=Mt(),r=t(h(e),2);m(r,{category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
structure Iff (a b : Prop) : Prop where
  intro ::
  mp : a → b
  mpr : b → a
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var de=t(ie,2);d(de,{children:(o,c)=>{var e=Ut(),r=t(h(e),4),s=t(y(r),2),u=t(y(s),2);m(u,{category:"ref",children:(v,p)=>{i();var P=$();P.nodeValue=`
class inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α
axiom Classical.choice {α : Sort u} : Nonempty α → α
`,a(v,P)},$$slots:{default:!0}}),x(s),x(r);var n=t(r,2);g(n,{category:"math",children:(v,p)=>{i();var P=Wt();i(2),a(v,P)},$$slots:{default:!0}}),i(2),a(o,e)},$$slots:{default:!0}});var ce=t(de,2);d(ce,{children:(o,c)=>{var e=Dt(),r=t(h(e),2);_(r,{get code(){return f},key:"Classical"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$();v.nodeValue=`
Classical.em (p : Prop) : p ∨ ¬p
absurd.{v} {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b
`,a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ue=t(ce,2);d(ue,{animate:!0,id:"dne",children:(o,c)=>{var e=zt(),r=t(h(e),2);_(r,{get code(){return f},key:"DNE",id:"proof-dne"}),a(o,e)},$$slots:{default:!0}});var ve=t(ue,2);d(ve,{animate:!0,id:"dne",children:(o,c)=>{var e=Xt(),r=t(h(e),2);_(r,{get code(){return f},key:"DNE'",id:"proof-dne"});var s=t(r,2);m(s,{category:"message",children:(n,v)=>{i();var p=$();p.nodeValue=`
			Or.elim {a b c : Prop} (h : a ∨ b) (left : a → c) (right : b → c) : c
			`,a(n,p)},$$slots:{default:!0}});var u=t(s,2);g(u,{category:"math",children:(n,v)=>{var p=jt();i(),a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var je=t(ve,2);d(je,{children:(o,c)=>{var e=Yt(),r=t(h(e),4);_(r,{get code(){return f},key:"Contrapositive"});var s=t(r,2);g(s,{category:"math",children:(u,n)=>{var v=Ht();i(3),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}}),x(k);var w=t(k,2),he=y(w);d(he,{children:(o,c)=>{var e=Jt();a(o,e)},$$slots:{default:!0}});var pe=t(he,2);d(pe,{children:(o,c)=>{var e=Kt(),r=t(h(e),4);m(r,{category:"message",children:(s,u)=>{i();var n=$();n.nodeValue=`
structure X where
  a : Nat

#check X.mk
#check X.a
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var $e=t(pe,2);d($e,{children:(o,c)=>{var e=Qt(),r=t(h(e),4);m(r,{category:"message",children:(s,u)=>{i();var n=$();n.nodeValue=`
X.destruct (x : X) ??? : Y
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var me=t($e,2);d(me,{animate:!0,children:(o,c)=>{var e=Zt(),r=t(h(e),4);m(r,{category:"ref",children:(u,n)=>{i();var v=$(`inductive Bool where
  | false
  | true`);a(u,v)},$$slots:{default:!0}});var s=t(r,2);m(s,{category:"ref",children:(u,n)=>{i();var v=$();v.nodeValue=`
Bool.rec.{u} {motive : Bool → Sort u}
  (false : motive false)
  (true : motive true)
  (t : Bool) : motive t
`,a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var fe=t(me,2);d(fe,{animate:!0,children:(o,c)=>{var e=tr(),r=t(h(e),2);_(r,{lines:"1|2",get code(){return f},key:"Bool.casesOn"});var s=t(r,2);m(s,{lines:"1|2",category:"message",children:(n,v)=>{i();var p=$(`1
2`);a(n,p)},$$slots:{default:!0}});var u=t(s,2);g(u,{category:"program",children:(n,v)=>{i();var p=er();i(2),a(n,p)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var _e=t(fe,2);d(_e,{animate:!0,children:(o,c)=>{var e=rr(),r=t(h(e),4);m(r,{category:"ref",lines:"2-3|4",children:(s,u)=>{i();var n=$();n.nodeValue=`
Bool.rec.{u} {motive : Bool → Sort u}
  (false : motive false)
  (true : motive true)
  (t : Bool)
	: motive t
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ge=t(_e,2);d(ge,{children:(o,c)=>{var e=or(),r=t(h(e),4);_(r,{lines:!0,get code(){return f},key:"Dependent type motive"});var s=t(r,2);g(s,{category:"program",children:(u,n)=>{i();var v=$("What is the type of this expression?");a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var ye=t(ge,2);d(ye,{children:(o,c)=>{var e=ar(),r=t(h(e),2);_(r,{get code(){return f},key:"Match Implementation"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$();v.nodeValue=`
def f.match_1.{u_1} : (motive : Weekday → Sort u_1) →
  (x : Weekday) →
    (Unit → motive Weekday.monday) →
      (Unit → motive Weekday.tuesday) →
        (Unit → motive Weekday.wednesday) → ((color : Nat) → motive (Weekday.thursday color)) → motive x :=
fun motive x h_1 h_2 h_3 h_4 => Weekday.casesOn x (h_1 ()) (h_2 ()) (h_3 ()) fun color => h_4 color
`,a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var xe=t(ye,2);d(xe,{children:(o,c)=>{var e=nr(),r=t(h(e),2);m(r,{category:"ref",children:(u,n)=>{i();var v=$();v.nodeValue=`
Point.rec.{u}
  {motive : Point → Sort u}
  (mk : (x y : Nat) → motive { x := x, y := y })
  (t : Point)
  : motive t
`,a(u,v)},$$slots:{default:!0}});var s=t(r,2);g(s,{category:"program",children:(u,n)=>{i();var v=$("Lean views structures as inductives of only one case.");a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Pe=t(xe,2);d(Pe,{children:(o,c)=>{var e=lr(),r=t(h(e),2);m(r,{category:"ref",children:(u,n)=>{i();var v=$();v.nodeValue=`
Nat.rec.{u} {motive : Nat → Sort u}
  (zero : motive Nat.zero)
  (succ : (n : Nat) → motive n → motive n.succ)
  (t : Nat)
  : motive t
`,a(u,v)},$$slots:{default:!0}});var s=t(r,2);g(s,{category:"program",children:(u,n)=>{i();var v=sr();i(2),a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var be=t(Pe,2);d(be,{children:(o,c)=>{var e=ir();i(2),a(o,e)},$$slots:{default:!0}});var Te=t(be,2);d(Te,{children:(o,c)=>{var e=dr(),r=t(h(e),2);_(r,{get code(){return f},key:"Triangle"});var s=t(r,2);m(s,{category:"message",children:(u,n)=>{i();var v=$("10");a(u,v)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Ee=t(Te,2);d(Ee,{children:(o,c)=>{var e=cr();i(2),a(o,e)},$$slots:{default:!0}});var Xe=t(Ee,2);d(Xe,{children:(o,c)=>{var e=ur();i(2),a(o,e)},$$slots:{default:!0}}),x(w);var Ae=t(w,2),ke=y(Ae);d(ke,{children:(o,c)=>{var e=vr();a(o,e)},$$slots:{default:!0}});var we=t(ke,2);d(we,{children:(o,c)=>{var e=hr(),r=t(h(e),2);m(r,{lines:"2|3|4|5-6",category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
Option.casesOn.{u_1, u}
  {α : Type u} -- Parameter
  {motive : Option α → Sort u_1} -- Motive
  (t : Option α) -- Major
  (none : motive none) -- Minor of \`.none\`
  (some : (val : α) → motive (some val)) -- Minor of \`.some\`
  : motive t
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Ne=t(we,2);d(Ne,{children:(o,c)=>{var e=pr(),r=t(h(e),4);_(r,{get code(){return f},key:"FixedArray"}),a(o,e)},$$slots:{default:!0}});var Ce=t(Ne,2);d(Ce,{children:(o,c)=>{var e=$r(),r=t(h(e),4);_(r,{lines:"true",get code(){return f},key:"Even-Odd List"}),a(o,e)},$$slots:{default:!0}});var qe=t(Ce,2);d(qe,{children:(o,c)=>{var e=mr(),r=t(h(e),2);m(r,{lines:"2|3|4-5|6|7",category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
FixedArray.rec.{u_1, u}
  {α : Type u}
  {motive : (a : Nat) → FixedArray α a → Sort u_1}
  (nil : motive 0 FixedArray.nil)
  (cons : {n : Nat} → (a : α) → (a_1 : FixedArray α n) → motive n a_1 → motive (n + 1) (FixedArray.cons a a_1))
  {a : Nat}
  (t : FixedArray α a) : motive a t
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Oe=t(qe,2);d(Oe,{children:(o,c)=>{var e=fr(),r=t(h(e),2);_(r,{get code(){return f},key:"FixedArray sum"}),a(o,e)},$$slots:{default:!0}});var Ie=t(Oe,2);d(Ie,{children:(o,c)=>{var e=Le(),r=t(h(e),2);m(r,{category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
EvenOddList.rec.{u_1, u} {α : Type u} {motive : (a : Bool) → EvenOddList α a → Sort u_1}
  (nil : motive true EvenOddList.nil)
  (cons :
    {isEven : Bool} →
      (a : α) → (a_1 : EvenOddList α isEven) → motive isEven a_1 → motive (!isEven) (EvenOddList.cons a a_1))
  {a : Bool} (t : EvenOddList α a) : motive a t
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}});var Fe=t(Ie,2);d(Fe,{animate:!0,children:(o,c)=>{var e=Ge(),r=t(h(e),4);_(r,{hasError:!0,get code(){return f},key:"Invalid Recursive Parameter"}),a(o,e)},$$slots:{default:!0}});var Se=t(Fe,2);d(Se,{animate:!0,children:(o,c)=>{var e=Ge(),r=t(h(e),4);_(r,{get code(){return f},key:"Type as Index"}),a(o,e)},$$slots:{default:!0}});var He=t(Se,2);return d(He,{children:(o,c)=>{var e=Le(),r=t(h(e),2);m(r,{lines:"2|3-6|7|8",category:"ref",children:(s,u)=>{i();var n=$();n.nodeValue=`
EvenOddList.rec.{u_1, u} {α : Type u}
  {motive : (a : Bool) → EvenOddList α a → Sort u_1}
  -- minors
  (nil : motive true EvenOddList.nil)
  (cons : {isEven : Bool} →
      (a : α) → (a_1 : EvenOddList α isEven) → motive isEven a_1 → motive (!isEven) (EvenOddList.cons a a_1))
  {a : Bool} -- Indices
  (t : EvenOddList α a) -- Major
  : motive a t
`,a(s,n)},$$slots:{default:!0}}),a(o,e)},$$slots:{default:!0}}),x(Ae),a(Ve,q),Ke(N,"lectureTitle",C),Je(We)}export{kr as component};
