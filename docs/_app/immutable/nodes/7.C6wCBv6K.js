import{a as n,f as i,t as v}from"../chunks/Bu-TWZrX.js";import{p as Ce,J as Ae,f as p,a as Ve,c as y,s as t,n as d,r as T}from"../chunks/1v7Msf3L.js";import{b as S}from"../chunks/DeC-8fQu.js";import{d as w}from"../chunks/DGWNd0oz.js";import"../chunks/DTO6QnFB.js";import{S as u,C as $,N as g}from"../chunks/Dhrx1ILH.js";import{d as Ee,C as _}from"../chunks/CoEJ802k.js";import{s as Ue,a as Be,b as De,c as Ge,d as Me}from"../chunks/Cds0F0WY.js";const We=`--- snippet Option Functions
-- Wraps a value
#check Option.some
-- Applies a function to the argument of an option
#check Option.map
-- Applies a function if an option is .some
#check Option.bind
--- snippet StateNatM
def StateNatM (α) := Nat → (Nat × α)
instance : Monad StateNatM where
  pure x := λ s => (s, x)
  bind m f := λ s =>
    let (s', x) := m s
    f x s'
def StateNatM.get : StateNatM Nat := λ s => (s, s)
def StateNatM.set (s : Nat) : StateNatM Unit
  := λ _ => (s, ())
--- snippet Stateful computation
/-- Adds 1 to the state and returns the previous state -/
def incrementState : StateNatM Nat :=
  .get >>=
  λ x => .set (x + 1) >>=
  λ _ => pure x
#eval incrementState 5
--- snippet do-notation
def mystery (s : String) : Option String := do
  let first ← s.get? 0
  return first.toString
#eval mystery "hi"
--- snippet Implementation of do
set_option pp.notation false
#print mystery
--- snippet Early Return
def mysteryM (hi : Nat) : Option Nat := do
  if hi < 5 then
    return 10
  -- else pure ()
  return hi + 1
#eval mysteryM 5
#eval mysteryM 4
--- snippet Reader
def truncator (s: String) : ReaderM Nat String := do
  return s.take (← read)
#eval truncator "abc" |>.run 2
--- snippet withReader
def reader1 : ReaderM Nat Nat := do
  return (← read) + 1
def reader2 : ReaderM Nat Nat := do
  withReader (λ s => s * 2) reader1
#eval reader2 |>.run 2
--- snippet Linear Congruential
def linCongrGen : StateM Nat Nat := do
  let prev ← get
  let next := (23 * prev + 14) % 79
  set next
  return next % 10
#eval linCongrGen.run 7
--- end

--- snippet Accumulation
def accumulation : Id Nat := do
  let mut acc := 0
  for i in List.range 5 do
    acc ← acc + i
  return acc
#eval accumulation.run
--- snippet Triangle
def triangle (x : Nat) : Nat := Id.run do
  let mut z := 0
  let mut acc := 0
  while z < x do
    z := z + 1
    acc := acc + z
  return acc
#eval triangle 5
--- snippet ReaderT
def replicatorM (pre : String) : ReaderT Nat Option (List Char) := do
  let times ← read
  let head ← pre.get? 0
  return List.replicate times head

#eval replicatorM "hi" |>.run 5
#eval replicatorM "" |>.run 5
--- snippet StateT
def visitorM : StateT Nat Option Nat := do
  let s ← get
  set (s + 1)
  match s with
    | 0 => .none
    | k+1 => .some k
#eval visitorM.run 5
--- snippet RandomT
abbrev RandomT := StateT Nat
def next [Monad m] : RandomT m Nat :=
  modifyGet λ s => (s, (2 * s + 4) % 7)
def generator : RandomT IO Unit := do
  IO.println s!"{← next}"
  IO.println s!"{← next}"
def main : IO Unit :=  generator.run' 2
#eval main
--- snippet Roulette
def roulette : OptionT (RandomT Id) Nat := do
  let r ← next (m := Id)
  if r == 0 then
    OptionT.fail
  return r
--- snippet Roulette'
def roulette' : RandomT Id (Option Nat) := do
  let r ← next (m := Id)
  if r == 0 then
    return .none
  return .some r
--- end
`;var je=i("<h2>Monads</h2>"),qe=i("<h3>A Philosophical Question</h3> <p>Is the world being constantly mutated, or is the world constantly being replaced by a new one? -Dr. Brad Lushman</p>",1),He=i("<h3>Fallibility Problem</h3> <!> <p>A function may need to fail, corresponding to returning a sum type.</p>",1),Je=i(`<h3>Impurity Problem</h3> <!> <p>A function may need to interact with the world or modify a state
		variable, corresponding to returning a product type.</p>`,1),Qe=i('<h3>Detour: Trains</h3> <div style="width: 50%" class="full-container svelte-errnrs"></div> <div class="fragment" id="passenger-0"></div> <div class="fragment" id="passenger-1"></div> <div class="fragment" id="passenger-2"></div> <div class="fragment" id="passenger-3"></div> <div class="fragment" id="passenger-4"></div>',1),Ye=i('<h3>Mutation of State</h3> <div class="full-container svelte-errnrs"></div> <div class="fragment" id="state-0"></div> <div class="fragment" id="state-1"></div> <div class="fragment" id="state-2"></div> <div class="fragment" id="state-3"></div>',1),Ke=i('<h3>Branch Line</h3> <div class="full-container svelte-errnrs"></div> <div class="fragment" id="branch-0"></div> <div class="fragment" id="branch-1"></div> <div class="fragment" id="branch-2"></div>',1),Xe=i("<h2>Functors and Monads</h2>"),Ze=i("<h3>Revisiting the Option Type</h3> <!>",1),et=i(`The <code>f</code> in <code>Functor</code> is a mapping from a type to
			another type, like <code>Option</code> or <code>List</code>. Its
			sensible to say "<code>List</code> is a functor".`,1),tt=i("<h3>Functor</h3> <!> <!>",1),rt=i("<h3>Functor Laws</h3> <ul><li><b>Identity</b>: <code>map id m = m</code></li> <li><b>Associativity</b>: <code>map f (map g m) = map (f ∘ g) m</code></li></ul>",1),ot=i("<h3>Pure</h3> <!> <p><code>Pure</code> abstracts the idea of encapsulating a type</p>",1),nt=i("You can also write <code>Bind.bind</code> as <code>&gt;&gt;=</code>.",1),at=i("<h3>Bind</h3> <!> <!>",1),st=i("<h3>Monad</h3> <!>",1),dt=i("<h3>Monad Laws</h3> <ul><li><b>Left Identity</b>: <code>bind (pure x) f = f x</code></li> <li><b>Right Identity</b>: <code>bind m pure = m</code></li> <li><b>Associativity</b>: <code>bind (bind m g) h = bind m (bind (pure ∘ g) h)</code></li></ul>",1),it=i("<h3>A Stateful Monad</h3> <!>",1),lt=i("<h3>A Stateful Monad</h3> <!> <!>",1),ct=i("<h3>Exercise</h3> <ul><li>Prove (in prose) that a monad is a functor</li> <li>Prove <code>StateNatM</code> is a monad</li> <li>Can you define <code>List</code> as an instance of <code>Functor</code> or <code>Monad</code>?</li></ul>",1),ut=i("<h2>Common Monads</h2>"),pt=i("<h3>Options</h3> <p>The <code>Option</code> type is a monad</p> <!>",1),ft=i("In a <code>do</code> block, you can also write <code>Pure.pure</code> as <code>return</code>.",1),vt=i("<h3>The <code>do</code> Notation</h3> <p>Writing binds is tedious! <code>do</code> is much easier.</p> <!> <!>",1),$t=i("The option <code>pp.notation</code> controls the printing of syntactic sugars.",1),ht=i("<h3>The <code>do</code> Notation</h3> <p>Under the hood, this is implemented with <code>bind</code></p> <!> <!> <!>",1),mt=i("<h3>Early Return</h3> <!> <!> <p>If not specified, the default <code>else</code> branch is <code>pure ()</code></p>",1),_t=i("<h3>Exercise</h3> <p>Design a monad which allows early return by failing with an error message (this is usually called an exception).</p> <!>",1),gt=i("<h3>The Identity Monad</h3> <!>",1),yt=i(`Use the notation <code>f x|&gt;.g</code> to access the member on a
			function result. This is called <b>pipeline syntax</b>.`,1),Tt=i("<h3>The <code>ReaderM</code> Monad</h3> <p><code>ReaderM</code> carries around an immutable state</p> <!> <!> <!>",1),xt=i("<h3><code>withReader</code></h3> <p>Substitute in a different reader using <code>withReader</code></p> <!> <!>",1),Pt=i("<h3>The <code>StateM</code> Monad</h3> <p>This is useful when a computation carries around a state.</p> <!> <!>",1),bt=i("<h3>Implementation of <code>ReaderM</code> and <code>StateM</code></h3> <!>",1),Mt=i("<h3>Exercise</h3> <p>Check that <code>State</code> and <code>Reader</code> conform to monadic laws.</p>",1),St=i(`<h3>Exercise</h3> <p>Define a <code>RecorderM</code> monad and a <code>print</code> function such that it
		collects the outputs of the print.</p> <!>`,1),wt=i("<h2>Loops</h2>"),Ot=i("<code>let mut</code> declares a mutable variable.",1),It=i("<h3><code>for</code>-loops</h3> <!> <!> <!>",1),Rt=i(`<h3><code>for</code>-loops</h3> <!> <p><code>β</code> represents the state carried over to the next
		iteration</p>`,1),Nt=i("<h3>Implementation of <code>for</code> loops</h3> <!>",1),kt=i("<h3><code>repeat</code>-loops</h3> <p>Creates an infinite loop.</p> <!>",1),Lt=i("<h3><code>while</code> loops</h3> <p><code>while</code> is just <code>repeat</code> with a <code>break</code></p> <!> <!>",1),Ft=i('<h2>Monad Transformers</h2> <aside class="notes">What if you want to use multiple monads?</aside>',1),zt=i("<h3><code>ReaderT</code></h3> <p><code>ReaderT</code> allows you to use a reader monad on top of another monad.</p> <!>",1),Ct=i("<h3><code>StateT</code></h3> <p>Like <code>ReaderT</code>, but for a state</p> <!>",1),At=i("<h3>Monad Lifting</h3> <p>Executing a monad inside another monad</p> <!>",1),Vt=i("<h3>Monad Lifting</h3> <!>",1),Et=i("<h3>Monad Lifting of <code>ReaderT</code> and <code>StateT</code></h3> <p><code>MonadLift</code> has been defined for these transformers</p> <!>",1),Ut=i("<code>abbrev</code> is a version of <code>def</code> that is transparent to type class inference.",1),Bt=i(`<h3>Use cases of Monad Transformers</h3> <!> <!> <!> <aside class="notes">Reader and State monad transformers are often used to provide context
			and state to otherwise purely functional programs.</aside>`,1),Dt=i("<h3><code>OptionT</code> and <code>ExceptT</code></h3> <p>Adds early return to a monad that otherwise has no early return.</p> <!>",1),Gt=i("<h3>Example: Roulette</h3> <!>",1),Wt=i("<h3>Example: Roulette</h3> <p>The roulette is equivalent to</p> <!>",1),jt=i('<h3>Monadic Stacks</h3> <div class="full-container svelte-errnrs"></div> <!>',1),qt=i(`Two monad transformers <b>commute</b> when their orders do not matter.
			This is rare! For example, two <code>StateT α</code> monad transformers
			commute.`,1),Ht=i("<h3>Ordering Monad Transformers</h3> <p>If <code>T1</code> and <code>T2</code> are monad transformers, usually <code>T1 (T2 m)</code> and <code>T2 (T1 m)</code> are fundamentally different.</p> <!>",1),Jt=i(`<section data-transition="zoom"><h2></h2> <aside class="notes">This lecture will be a review for Haskell users out there, but if you have
		not seen them, the contents in this lecture will be a bit
		counterintuitive.</aside></section> <section><!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section>`,1);function or(Se,we){Ce(we,!0);const Oe="Monads: Impurity and Fallibility",h=Ee(We);let x,P,b,M;Ae(async()=>{w.reveal!==void 0&&(w.reveal.on("slidechanged",async r=>{for(const l of r.currentSlide.children){if(l==x){await Ue(x);break}if(l==b){await Be(b);break}if(l==P){await De(P);break}if(l==M){await Ge(M);break}}}),w.reveal.on("fragmentshown",r=>{console.log(`${r.fragment}`),Me(r.fragment,!0)}),w.reveal.on("fragmenthidden",r=>{Me(r.fragment,!1)}))});var Ie={lectureTitle:Oe},L=Jt(),O=p(L),Re=y(O);Re.textContent="Monads: Impurity and Fallibility",d(2),T(O);var I=t(O,2),F=y(I);u(F,{children:(r,l)=>{var e=je();n(r,e)},$$slots:{default:!0}});var z=t(F,2);u(z,{children:(r,l)=>{var e=qe();d(2),n(r,e)},$$slots:{default:!0}});var C=t(z,2);u(C,{children:(r,l)=>{var e=He(),o=t(p(e),2);$(o,{children:(s,c)=>{d();var a=v(`def echo (s : String) : Option String :=
  match s.get? 0 with
  | .some x => s ++ x.toString
  | .none => .none`);n(s,a)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var A=t(C,2);u(A,{children:(r,l)=>{var e=Je(),o=t(p(e),2);$(o,{children:(s,c)=>{d();var a=v(`def ping : ?? =
  IO.println "Output"`);n(s,a)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var V=t(A,2);u(V,{children:(r,l)=>{var e=Qe(),o=t(p(e),2);S(o,s=>x=s,()=>x),d(10),n(r,e)},$$slots:{default:!0}});var E=t(V,2);u(E,{children:(r,l)=>{var e=Ye(),o=t(p(e),2);S(o,s=>P=s,()=>P),d(8),n(r,e)},$$slots:{default:!0}});var Ne=t(E,2);u(Ne,{children:(r,l)=>{var e=Ke(),o=t(p(e),2);S(o,s=>b=s,()=>b),d(6),n(r,e)},$$slots:{default:!0}}),T(I);var R=t(I,2),U=y(R);u(U,{children:(r,l)=>{var e=Xe();n(r,e)},$$slots:{default:!0}});var B=t(U,2);u(B,{children:(r,l)=>{var e=Ze(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
inductive Option (α) where
  | none : Option α
  | some (val : α) : Option α

def Option.map (f : α → β) : Option α → Option β
  | some x => some (f x)
  | none   => none
def Option.bind : Option α → (α → Option β) → Option β
  | none,   _ => none
  | some a, f => f a
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var D=t(B,2);u(D,{children:(r,l)=>{var e=tt(),o=t(p(e),2);$(o,{category:"ref",children:(c,a)=>{d();var f=v();f.nodeValue="\nclass Functor (f : Type u → Type v) : Type (max (u+1) v) where\n  /-- If `f : α → β` and `x : F α` then `f <$> x : F β`. -/\n  map : {α β : Type u} → (α → β) → f α → f β\n",n(c,f)},$$slots:{default:!0}});var s=t(o,2);g(s,{category:"program",children:(c,a)=>{d();var f=et();d(10),n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var G=t(D,2);u(G,{children:(r,l)=>{var e=rt();d(2),n(r,e)},$$slots:{default:!0}});var W=t(G,2);u(W,{children:(r,l)=>{var e=ot(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
class Pure (f : Type u → Type v) where
  pure {α : Type u} : α → f α
`,n(s,a)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var j=t(W,2);u(j,{children:(r,l)=>{var e=at(),o=t(p(e),2);$(o,{category:"ref",children:(c,a)=>{d();var f=v();f.nodeValue="\nclass Bind (m : Type u → Type v) where\n  /-- If `x : m α` and `f : α → m β`, then `x >>= f : m β` represents the\n  result of executing `x` to get a value of type `α` and then passing it to `f`. -/\n  bind : {α β : Type u} → m α → (α → m β) → m β\n",n(c,f)},$$slots:{default:!0}});var s=t(o,2);g(s,{category:"program",children:(c,a)=>{d();var f=nt();d(4),n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var q=t(j,2);u(q,{children:(r,l)=>{var e=st(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
class Monad (m : Type u → Type v) extends
    Functor m, Pure m, Bind m : Type (max (u+1) v) where
  map      f x := bind x (Function.comp pure f)
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var H=t(q,2);u(H,{children:(r,l)=>{var e=dt();d(2),n(r,e)},$$slots:{default:!0}});var J=t(H,2);u(J,{animate:!0,children:(r,l)=>{var e=it(),o=t(p(e),2);_(o,{get code(){return h},key:"StateNatM"}),n(r,e)},$$slots:{default:!0}});var Q=t(J,2);u(Q,{animate:!0,children:(r,l)=>{var e=lt(),o=t(p(e),2);_(o,{get code(){return h},key:"Stateful computation"});var s=t(o,2);g(s,{category:"program",children:(c,a)=>{d();var f=v("The bind operator is associative to the right.");n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ke=t(Q,2);u(ke,{children:(r,l)=>{var e=ct();d(2),n(r,e)},$$slots:{default:!0}}),T(R);var N=t(R,2),Y=y(N);u(Y,{children:(r,l)=>{var e=ut();n(r,e)},$$slots:{default:!0}});var K=t(Y,2);u(K,{children:(r,l)=>{var e=pt(),o=t(p(e),4);$(o,{category:"ref",children:(s,c)=>{d();var a=v(`instance : Monad Option where
  pure := Option.some
  bind := Option.bind`);n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var X=t(K,2);u(X,{animate:!0,id:"do",children:(r,l)=>{var e=vt(),o=t(p(e),4);_(o,{get code(){return h},key:"do-notation"});var s=t(o,2);g(s,{category:"program",children:(c,a)=>{d();var f=ft();d(6),n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Z=t(X,2);u(Z,{animate:!0,id:"do",children:(r,l)=>{var e=ht(),o=t(p(e),4);_(o,{get code(){return h},key:"Implementation of do"});var s=t(o,2);$(s,{category:"message",children:(a,f)=>{d();var m=v(`def mystery : String → Option String :=
  fun s => Bind.bind (s.get? 0) fun first => pure first.toString`);n(a,m)},$$slots:{default:!0}});var c=t(s,2);g(c,{category:"program",children:(a,f)=>{d();var m=$t();d(2),n(a,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ee=t(Z,2);u(ee,{children:(r,l)=>{var e=mt(),o=t(p(e),2);_(o,{get code(){return h},key:"Early Return"});var s=t(o,2);$(s,{category:"message",children:(c,a)=>{d();var f=v(`some 6
some 10`);n(c,f)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var te=t(ee,2);u(te,{children:(r,l)=>{var e=_t(),o=t(p(e),4);$(o,{children:(s,c)=>{d();var a=v(`def compute (x : Nat) : ExceptionM Nat := do
  if x == 0 then
		.fail "cannot divide by 0"
  let y := 15 / x
  return y
#eval (compute 0).run`);n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var re=t(te,2);u(re,{children:(r,l)=>{var e=gt(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v(`def Id (type : Type u) : Type u := type

instance : Monad Id where
  pure x := x
  bind x f := f x
  map f x := f x`);n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var oe=t(re,2);u(oe,{children:(r,l)=>{var e=Tt(),o=t(p(e),4);_(o,{get code(){return h},key:"Reader"});var s=t(o,2);$(s,{category:"message",children:(a,f)=>{d();var m=v('"ab"');n(a,m)},$$slots:{default:!0}});var c=t(s,2);g(c,{category:"program",children:(a,f)=>{d();var m=yt();d(4),n(a,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ne=t(oe,2);u(ne,{children:(r,l)=>{var e=xt(),o=t(p(e),4);_(o,{get code(){return h},key:"withReader"});var s=t(o,2);$(s,{category:"message",children:(c,a)=>{d();var f=v("5");n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ae=t(ne,2);u(ae,{children:(r,l)=>{var e=Pt(),o=t(p(e),4);_(o,{get code(){return h},key:"Linear Congruential"});var s=t(o,2);$(s,{category:"message",children:(c,a)=>{d();var f=v("(7, 17)");n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var se=t(ae,2);u(se,{children:(r,l)=>{var e=bt(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
def ReaderM.{u} (ρ α : Type u) := ρ → α
def StateM.{u} (σ α : Type u) := σ → (α, σ)
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var de=t(se,2);u(de,{children:(r,l)=>{var e=Mt();d(2),n(r,e)},$$slots:{default:!0}});var Le=t(de,2);u(Le,{children:(r,l)=>{var e=St(),o=t(p(e),4);$(o,{children:(s,c)=>{d();var a=v(`def talk : RecorderM Unit := do
  .print "hi"
  .print "terminal"
#eval talk.run -- ["hi", "terminal"]`);n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}}),T(N);var k=t(N,2),ie=y(k);u(ie,{children:(r,l)=>{var e=wt();n(r,e)},$$slots:{default:!0}});var le=t(ie,2);u(le,{children:(r,l)=>{var e=It(),o=t(p(e),2);_(o,{get code(){return h},key:"Accumulation"});var s=t(o,2);$(s,{category:"message",children:(a,f)=>{d();var m=v("10");n(a,m)},$$slots:{default:!0}});var c=t(s,2);g(c,{category:"program",children:(a,f)=>{var m=Ot();d(),n(a,m)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ce=t(le,2);u(ce,{children:(r,l)=>{var e=Rt(),o=t(p(e),2);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
inductive ForInStep (α : Type u) where
  -- Breaks/Returns from the loop
  | done  : α → ForInStep α
  -- Continues to the next iteration
  | yield : α → ForInStep α
class ForIn (m : Type u₁ → Type u₂) (ρ : Type u) (α : outParam (Type v)) where
  forIn {β} [Monad m] (x : ρ) (b : β) (f : α → β → m (ForInStep β)) : m β
`,n(s,a)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var ue=t(ce,2);u(ue,{children:(r,l)=>{var e=Nt(),o=t(p(e),2);$(o,{category:"ref",lines:"5-8",children:(s,c)=>{d();var a=v();a.nodeValue=`
def accumulation : Id Nat :=
have z := 0;
do
let __s ←
  forIn (List.range 5) z fun i __s =>
      have z := __s;
      have z := z + i;
      pure (ForInStep.yield z)
have z : Nat := __s
z
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var pe=t(ue,2);u(pe,{children:(r,l)=>{var e=kt(),o=t(p(e),4);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
inductive Loop where
  | mk
partial def Loop.forIn {β : Type u} {m : Type u → Type v} [Monad m] (_ : Loop) (init : β) (f : Unit → β → m (ForInStep β)) : m β :=
  let rec @[specialize] loop (b : β) : m β := do
    match ← f () b with
      | ForInStep.done b  => pure b
      | ForInStep.yield b => loop b
  loop init
instance : ForIn m Loop Unit where
  forIn := Loop.forIn
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var Fe=t(pe,2);u(Fe,{children:(r,l)=>{var e=Lt(),o=t(p(e),4);_(o,{get code(){return h},key:"Triangle"});var s=t(o,2);$(s,{category:"message",children:(c,a)=>{d();var f=v("15");n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}}),T(k);var fe=t(k,2),ve=y(fe);u(ve,{children:(r,l)=>{var e=Ft();d(2),n(r,e)},$$slots:{default:!0}});var $e=t(ve,2);u($e,{children:(r,l)=>{var e=zt(),o=t(p(e),4);_(o,{get code(){return h},key:"ReaderT"}),n(r,e)},$$slots:{default:!0}});var he=t($e,2);u(he,{children:(r,l)=>{var e=Ct(),o=t(p(e),4);_(o,{get code(){return h},key:"StateT"}),n(r,e)},$$slots:{default:!0}});var me=t(he,2);u(me,{children:(r,l)=>{var e=At(),o=t(p(e),4);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue="\nclass MonadLift (m : semiOutParam (Type u → Type v)) (n : Type u → Type w) where\n  /-- Lifts a value from monad `m` into monad `n`. -/\n  monadLift : {α : Type u} → m α → n α\n",n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var _e=t(me,2);u(_e,{children:(r,l)=>{var e=Vt(),o=t(p(e),2);$(o,{lines:"1-5|7-9|11-16|18",children:(s,c)=>{d();var a=v();a.nodeValue=`
instance : MonadLift (ReaderM Nat) (ReaderT Nat Option) where
  monadLift m := do
    let s ← read
    let z := m.run s
    return z

def mysteryPureM : ReaderM Nat Nat := do
  let s ← read
  return s + s

def mysteryM : ReaderT Nat Option Nat := do
  let s ← read
  let pure ← mysteryPureM
  match s with
    | 0 => .none
    | k+1 => .some (k + pure)

#eval mysteryM.run 5
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ge=t(_e,2);u(ge,{children:(r,l)=>{var e=Et(),o=t(p(e),4);$(o,{category:"ref",children:(s,c)=>{d();var a=v();a.nodeValue=`
instance  : MonadLift m (ReaderT ρ m) where
  monadLift x := fun _ => x
protected def lift {α : Type u} (t : m α) : StateT σ m α :=
  fun s => do let a ← t; pure (a, s)
instance : MonadLift m (StateT σ m) := ⟨StateT.lift⟩
`,n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ye=t(ge,2);u(ye,{children:(r,l)=>{var e=Bt(),o=t(p(e),2);_(o,{get code(){return h},key:"RandomT"});var s=t(o,2);$(s,{category:"message",children:(a,f)=>{d();var m=v(`2
1`);n(a,m)},$$slots:{default:!0}});var c=t(s,2);g(c,{category:"program",children:(a,f)=>{var m=Ut();d(3),n(a,m)},$$slots:{default:!0}}),d(2),n(r,e)},$$slots:{default:!0}});var Te=t(ye,2);u(Te,{children:(r,l)=>{var e=Dt(),o=t(p(e),4);$(o,{lines:"1-2|3-4|5-8|9-10",category:"ref",children:(s,c)=>{d();var a=v(`def OptionT (m : Type u → Type v) (α : Type u) : Type v :=
  m (Option α)
protected def mk (x : m (Option α)) : OptionT m α :=
  x
protected def bind (x : OptionT m α) (f : α → OptionT m β) : OptionT m β := OptionT.mk do
  match (← x) with
  | some a => f a
  | none   => pure none
protected def pure (a : α) : OptionT m α := OptionT.mk do
  pure (some a)`);n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var xe=t(Te,2);u(xe,{animate:!0,children:(r,l)=>{var e=Gt(),o=t(p(e),2);_(o,{get code(){return h},key:"Roulette"}),n(r,e)},$$slots:{default:!0}});var Pe=t(xe,2);u(Pe,{animate:!0,children:(r,l)=>{var e=Wt(),o=t(p(e),4);_(o,{get code(){return h},key:"Roulette'"}),n(r,e)},$$slots:{default:!0}});var be=t(Pe,2);u(be,{children:(r,l)=>{var e=jt(),o=t(p(e),2);S(o,c=>M=c,()=>M);var s=t(o,2);$(s,{category:"ref",children:(c,a)=>{d();var f=v();f.nodeValue="StateT Acc StateT Memory StateT IO Id Unit",n(c,f)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}});var ze=t(be,2);return u(ze,{children:(r,l)=>{var e=Ht(),o=t(p(e),4);g(o,{category:"program",children:(s,c)=>{d();var a=qt();d(4),n(s,a)},$$slots:{default:!0}}),n(r,e)},$$slots:{default:!0}}),T(fe),n(Se,L),Ve(Ie)}export{or as component};
