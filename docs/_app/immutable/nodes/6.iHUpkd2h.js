import{a as o,f as i,t as $}from"../chunks/Bu-TWZrX.js";import"../chunks/DY-n03l9.js";import{p as he,f as p,a as pe,c as I,s as t,n as l,r as k,t as g}from"../chunks/1v7Msf3L.js";import{s as y}from"../chunks/DnGFw-rn.js";import{b as $e}from"../chunks/CcTWKgcm.js";import{i as fe}from"../chunks/Da_Oyc2e.js";import{S as u,N as _,C as f}from"../chunks/Dhrx1ILH.js";import{d as ve,C as O}from"../chunks/CoEJ802k.js";const _e=`--- snippet Println
def simplePrint : IO Nat := do
  IO.println "hi"
  return 5
#eval simplePrint
--- snippet Println'
def interpolation : IO Unit := do
  let x := 1
  println! "{x + x}"
#eval interpolation
--- snippet IO Exception
def fallible (n : Nat) : IO Unit := do
  if n == 0 then
    throw (.userError "I can't process 0")
  else
    IO.println s!"{n}"
def catching : IO Unit := do
  try
    fallible 5
    fallible 0
  catch ex =>
    IO.println s!"{ex.toString}"
#eval catching
--- snippet Throw Syntactic Sugar
def fallible' (n? : Option Nat) : IO Unit := do
  let .some n := n? | throw $ .userError "No number provided."
  IO.println s!"{n}"
#eval fallible' .none
--- snippet Finally
def catching' : IO Unit := do
  try
    fallible 5
    fallible 0
  catch ex =>
    IO.println s!"{ex.toString}"
  finally
    IO.println "This will run regardless"
--- snippet Panic
def cant (n : Nat) : Nat :=
  if n < 1 then
    panic "can't handle this case"
  else
    n - 1
`,me=`def main : IO Unit := do
  let c ← (← IO.getStdin).getLine
  IO.println c
`,ge=`def main : IO Unit := do
  let task1 ← EIO.asTask (task 1)
  let task2 ← EIO.asTask (task 2)
  let result1 := task1.get.toOption.getD 0
  let result2 := task2.get.toOption.getD 0
  IO.println s!"{result1}, {result2}"
  where
  task (n : Nat) : IO Nat := do
    IO.println s!"{n}"
    return n * n
`,ye=`def main : IO Unit := do
  let site ← IO.mkRef 0
  let task1 ← EIO.asTask (worker site 1)
  let task2 ← EIO.asTask (worker site 2)
  let .ok _ := task1.get | panic "task failed"
  let .ok _ := task2.get | panic "task failed"
  println! "{← site.get}"
  where
  worker (site : IO.Ref Nat) (id : Nat) : IO Unit := do
    let v ← site.get
    site.set (v + id)
`,Oe=`def main : IO Unit := do
  let site ← IO.Mutex.new 0
  let task1 ← EIO.asTask (worker site 1)
  let task2 ← EIO.asTask (worker site 2)
  let .ok _ := task1.get | panic "task failed"
  let .ok _ := task2.get | panic "task failed"
  site.atomically do println! "{← get}"
  where
  worker (site : IO.Mutex Nat) (id : Nat) : IO Unit :=
    site.atomically do
      let v ← get
      set (v + id)
`,Ie=`def count : IO Nat := do
  let mut acc := 0
  repeat
    acc := acc + 1
    if ← IO.checkCanceled then
      return acc
  return 0

def main : IO Unit := do
  let task ← EIO.asTask count
  IO.sleep 100
  IO.cancel task
  let .ok n := task.get | panic "Task failed"
  IO.println s!"Counted {n}"
`,ke=`import Std.Sync.Channel

def producer (ch : Std.Channel Nat) : IO Unit := do
  for i in List.range 100 do
    ch.send i
    IO.sleep 10
  ch.close
def consumer (ch : Std.Channel Nat) : IO Nat := do
  let mut acc := 0
  for v in ch.sync do
    acc := acc + v
  return acc
def main : IO Unit := do
  let ch ← Std.Channel.new
  let _taskP ← EIO.asTask (producer ch)
  let taskC ← EIO.asTask (consumer ch)
  let .ok sum := taskC.get | panic "task failed"
  IO.println s!"Sum: {sum}"
`;var xe=i("<h2><code>IO</code></h2>"),Pe=i("<code>#eval</code> can also run IO monads.",1),ne=i("<h3>Standard Output</h3> <!> <!>",1),Te=i(`<code>println!</code> is just <code>IO.println</code> with automatic
			string interpolation.`,1),we=i("<h3>Console Standard I/O</h3> <p>A simple echo program</p> <!>",1),be=i("<h3>Other IO Functions</h3> <ul><li>File Read/write</li> <li>Sleep</li> <li>Spawn subprocess</li></ul>",1),Ce=i("<h3>The Definition of <code>IO</code></h3> <p><code>IO</code> is a monad!</p> <!>",1),Ee=i("<h3><code>EStateM</code></h3> <p><code>EStateM</code> is a state monad with exception</p> <!>",1),Se=i("<h3><code>The World</code></h3> <!> <!> <p><code>IO.RealWorld</code> is a placeholder to represent the world state outside of this program</p> <!>",1),Me=i("<h2>Exception Handling</h2>"),Re=i("<h3>IO Exceptions</h3> <!> <!>",1),Ue=i("<h3><code>MonadExcept</code></h3> <!> <ul><li><code>throw</code> throws an error of type <code>ε</code> to the nearest catching block.</li> <li><code>tryCatch</code> executes <code>body</code> and calls <code>handler</code> for any error.</li></ul>",1),Ne=i("<h3>The <code>try</code>-<code>catch</code> block</h3> <p>Lean provides a syntactic sugar for immediate return after match failure.</p> <!>",1),Fe=i('<h3>The <code>finally</code> Block</h3> <!> <p>The "finalizer" is executed regardless of the success or failure of <code>x</code></p>',1),Be=i("<h3>The <code>try</code>-<code>catch</code>-<code>finally</code> block</h3> <!> <!>",1),qe=i("<h3>Exercise</h3> <ul><li>Can <code>MonadExcept</code> be implemented for the <code>Option</code> type? What is <code>ε</code>?</li> <li>Does it make sense to define <code>MonadFinally</code> for <code>Option</code>? What about <code>Id</code>?</li></ul>",1),We=i(`<code>panic</code> (and the string interpolated <code>panic!</code>)
			can be used for pure function as well, but it requires whatever type it
			replaces to inhabitable.`,1),ze=i("<h3>Panic</h3> <!> <!> <!>",1),Le=i("<h2>Concurrency and References</h2>"),Ae=i("<h3>Tasks</h3> <p><code>IO</code> can be executed concurrently</p> <ul><li><code>EIO.asTask</code>: Executes an <code>IO</code> monad asynchronously. Returns <code>Task</code> object</li> <li><code>Task.pure</code>: Construct a task which is already finished</li> <li><code>Task.get</code>: Wait until a task is done, and fetches its return value</li></ul>",1),De=i("<h3>Tasks</h3> <!> <!>",1),Ve=i("<h3>Exercise</h3> <p>Modify the previous example so a variable number of tasks can be run</p>",1),je=i("<code>ST</code> is another monad! Don't worry. It automatically lifts to <code>IO</code>.",1),He=i("<h3>References</h3> <p>Lean provides functions to synchronize data between tasks. <!> <!></p>",1),Ge=i("This is an example of <b>race condition</b>: The program's output depends on the order of thread execution.",1),Je=i("<h3>Synchronization</h3> <!> <p>The output is randomly 1,2, or 3</p> <!>",1),Ke=i("<h3>Synchronization</h3> <!> <p>The output is consistently 3</p>",1),Qe=i(`<code>AtomicT</code> is a monad transformer which makes available <code>get</code> and <code>set</code> to modify the Mutex's state.
			Mutexes guard <i>data</i>, not <i>code</i>. (like Rust)`,1),Xe=i("<h3>Mutex</h3> <!> <!>",1),Ye=i(`Lean's concurrency model is <i>coöperative</i>: A long-running task is
			responsible for checking cancellation flags and halting on its own
			accord.`,1),Ze=i("<h3>Cancellation</h3> <!> <!>",1),et=i("<h3>Cancellation</h3> <!>",1),ae=i("<h3>Channel</h3> <!>",1),tt=i("<h3>Other Synchronization Primitives</h3> <ul><li><code>BaseMutex</code>: Mutex with no guarded data</li> <li><code>Promise</code>: Can be fulfilled by another thread</li> <li><code>CancelToken</code>: A flag to cancel a computation</li> <li><code>Condvar</code>: Waits on a resource to become available</li></ul>",1),rt=i("<h3>Exercise</h3> <p>Implement a <code>Channel</code> with <code>Mutex</code> and a <code>List</code>. This channel would not be very efficient.</p>",1),ot=i('<section data-transition="zoom"><h2></h2> <aside class="notes">The overarching theme of this lecture is we can control when a computation happens.</aside></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!></section> <section><!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!> <!></section>',1);function ht(se,w){he(w,!1);const b="IO, Exceptions, Concurrency",m=ve(_e);var le={lectureTitle:b};fe();var C=ot(),x=p(C),de=I(x);de.textContent="IO, Exceptions, Concurrency",l(2),k(x);var P=t(x,2),E=I(P);u(E,{children:(r,h)=>{var e=xe();o(r,e)},$$slots:{default:!0}});var S=t(E,2);u(S,{children:(r,h)=>{var e=ne(),n=t(p(e),2);O(n,{lines:"true",get code(){return m},key:"Println"});var s=t(n,2);_(s,{category:"program",children:(d,a)=>{var c=Pe();l(),o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var M=t(S,2);u(M,{children:(r,h)=>{var e=ne(),n=t(p(e),2);O(n,{lines:"true",get code(){return m},key:"Println'"});var s=t(n,2);_(s,{category:"program",children:(d,a)=>{var c=Te();l(3),o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var R=t(M,2);u(R,{children:(r,h)=>{var e=we(),n=t(p(e),4);f(n,{children:(s,d)=>{l();var a=$();g(()=>y(a,me)),o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var U=t(R,2);u(U,{children:(r,h)=>{var e=be();l(2),o(r,e)},$$slots:{default:!0}});var N=t(U,2);u(N,{children:(r,h)=>{var e=Ce(),n=t(p(e),4);f(n,{category:"ref",children:(s,d)=>{l();var a=$(`def EIO (ε : Type) : Type → Type := EStateM ε IO.RealWorld
abbrev IO : Type → Type := EIO IO.Error`);o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var F=t(N,2);u(F,{children:(r,h)=>{var e=Ee(),n=t(p(e),4);f(n,{category:"ref",children:(s,d)=>{l();var a=$(`inductive Result (ε σ α : Type u) where
  | ok    : α → σ → Result ε σ α
  | error : ε → σ → Result ε σ α
def EStateM (ε σ α : Type u) := σ → Result ε σ α`);o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var ie=t(F,2);u(ie,{children:(r,h)=>{var e=Se(),n=t(p(e),2);f(n,{category:"ref",children:(a,c)=>{l();var v=$(`opaque IO.RealWorld : Type := Unit
#reduce IO`);o(a,v)},$$slots:{default:!0}});var s=t(n,2);f(s,{category:"message",children:(a,c)=>{l();var v=$("fun α => IO.RealWorld → EStateM.Result IO.Error IO.RealWorld α");o(a,v)},$$slots:{default:!0}});var d=t(s,4);_(d,{category:"program",children:(a,c)=>{l();var v=$(`Is an impure function modifying the world, or is the world being
			replaced by a new world? That is a philosophical question.`);o(a,v)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}}),k(P);var T=t(P,2),B=I(T);u(B,{children:(r,h)=>{var e=Me();o(r,e)},$$slots:{default:!0}});var q=t(B,2);u(q,{children:(r,h)=>{var e=Re(),n=t(p(e),2);O(n,{lines:"true",get code(){return m},key:"IO Exception"});var s=t(n,2);f(s,{category:"message",children:(d,a)=>{l();var c=$(`5
I can't process 0`);o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var W=t(q,2);u(W,{children:(r,h)=>{var e=Ue(),n=t(p(e),2);f(n,{category:"ref",children:(s,d)=>{l();var a=$();a.nodeValue=`
class MonadExcept (ε : Type u) (m : Type v → Type w) where
  throw {α : Type v} : ε → m α
  tryCatch {α : Type v} (body : m α) (handler : ε → m α) : m α
`,o(s,a)},$$slots:{default:!0}}),l(2),o(r,e)},$$slots:{default:!0}});var z=t(W,2);u(z,{children:(r,h)=>{var e=Ne(),n=t(p(e),4);O(n,{lines:"true",get code(){return m},key:"Throw Syntactic Sugar"}),o(r,e)},$$slots:{default:!0}});var L=t(z,2);u(L,{children:(r,h)=>{var e=Fe(),n=t(p(e),2);f(n,{category:"ref",children:(s,d)=>{l();var a=$();a.nodeValue=`
class MonadFinally (m : Type u → Type v) where
  tryFinally' {α β} : m α → (Option α → m β) → m (α × β)
@[always_inline, inline]
def tryFinally {m : Type u → Type v} {α β : Type u} [MonadFinally m] [Functor m] (x : m α) (finalizer : m β) : m α :=
  let y := tryFinally' x (fun _ => finalizer)
  (·.1) <$> y
`,o(s,a)},$$slots:{default:!0}}),l(2),o(r,e)},$$slots:{default:!0}});var A=t(L,2);u(A,{children:(r,h)=>{var e=Be(),n=t(p(e),2);O(n,{lines:"true",get code(){return m},key:"Finally"});var s=t(n,2);f(s,{category:"message",children:(d,a)=>{l();var c=$(`5
I can't process 0
This will run regardless`);o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var D=t(A,2);u(D,{children:(r,h)=>{var e=qe();l(2),o(r,e)},$$slots:{default:!0}});var ce=t(D,2);u(ce,{children:(r,h)=>{var e=ze(),n=t(p(e),2);O(n,{lines:"true",get code(){return m},key:"Panic"});var s=t(n,2);f(s,{category:"message",children:(a,c)=>{l();var v=$("can't handle this case");o(a,v)},$$slots:{default:!0}});var d=t(s,2);_(d,{category:"program",children:(a,c)=>{var v=We();l(3),o(a,v)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}}),k(T);var V=t(T,2),j=I(V);u(j,{children:(r,h)=>{var e=Le();o(r,e)},$$slots:{default:!0}});var H=t(j,2);u(H,{children:(r,h)=>{var e=Ae();l(4),o(r,e)},$$slots:{default:!0}});var G=t(H,2);u(G,{children:(r,h)=>{var e=De(),n=t(p(e),2);f(n,{children:(d,a)=>{l();var c=$();g(()=>y(c,ge)),o(d,c)},$$slots:{default:!0}});var s=t(n,2);f(s,{category:"message",children:(d,a)=>{l();var c=$(`2
1
1, 4`);o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var J=t(G,2);u(J,{children:(r,h)=>{var e=Ve();l(2),o(r,e)},$$slots:{default:!0}});var K=t(J,2);u(K,{children:(r,h)=>{var e=He(),n=t(p(e),2),s=t(I(n));f(s,{category:"ref",children:(a,c)=>{l();var v=$();v.nodeValue=`
opaque mkRef {σ α} (a : α) : ST σ (Ref σ α)
opaque Ref.get {σ α} (r : @& Ref σ α) : ST σ α
opaque Ref.set {σ α} (r : @& Ref σ α) (a : α) : ST σ Unit
opaque Ref.swap {σ α} (r : @& Ref σ α) (a : α) : ST σ α
`,o(a,v)},$$slots:{default:!0}});var d=t(s,2);_(d,{category:"program",children:(a,c)=>{var v=je();l(3),o(a,v)},$$slots:{default:!0}}),k(n),o(r,e)},$$slots:{default:!0}});var Q=t(K,2);u(Q,{animate:!0,children:(r,h)=>{var e=Je(),n=t(p(e),2);f(n,{id:"ref-sync",children:(d,a)=>{l();var c=$();g(()=>y(c,ye)),o(d,c)},$$slots:{default:!0}});var s=t(n,4);_(s,{category:"program",children:(d,a)=>{l();var c=Ge();l(2),o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var X=t(Q,2);u(X,{animate:!0,children:(r,h)=>{var e=Ke(),n=t(p(e),2);f(n,{id:"ref-sync",children:(s,d)=>{l();var a=$();g(()=>y(a,Oe)),o(s,a)},$$slots:{default:!0}}),l(2),o(r,e)},$$slots:{default:!0}});var Y=t(X,2);u(Y,{children:(r,h)=>{var e=Xe(),n=t(p(e),2);f(n,{category:"ref",children:(d,a)=>{l();var c=$();c.nodeValue=`
def Mutex.new (a : α) : BaseIO (Mutex α)
def Mutex.atomically [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    (mutex : Mutex α) (k : AtomicT α m β) : m β
`,o(d,c)},$$slots:{default:!0}});var s=t(n,2);_(s,{category:"program",children:(d,a)=>{var c=Qe();l(9),o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var Z=t(Y,2);u(Z,{animate:!0,children:(r,h)=>{var e=Ze(),n=t(p(e),2);f(n,{category:"ref",children:(d,a)=>{l();var c=$(`/-- Check if the task's cancellation flag has been set by calling \`IO.cancel\` or dropping the last reference to the task. -/
@[extern "lean_io_check_canceled"] opaque checkCanceled : BaseIO Bool

/-- Request cooperative cancellation of the task. The task must explicitly call \`IO.checkCanceled\` to react to the cancellation. -/
@[extern "lean_io_cancel"] opaque cancel : @& Task α → BaseIO Unit`);o(d,c)},$$slots:{default:!0}});var s=t(n,2);_(s,{category:"program",children:(d,a)=>{l();var c=Ye();l(2),o(d,c)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var ee=t(Z,2);u(ee,{animate:!0,children:(r,h)=>{var e=et(),n=t(p(e),2);f(n,{children:(s,d)=>{l();var a=$();g(()=>y(a,Ie)),o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var te=t(ee,2);u(te,{animate:"true",children:(r,h)=>{var e=ae(),n=t(p(e),2);f(n,{category:"ref",children:(s,d)=>{l();var a=$(`def Channel.new : BaseIO (Channel α)
def Channel.send (ch : Channel α) (v : α) : BaseIO Unit
def Channel.close (ch : Channel α) : BaseIO Unit
def Channel.recv? (ch : Channel α) : BaseIO (Task (Option α))`);o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var re=t(te,2);u(re,{animate:"true",children:(r,h)=>{var e=ae(),n=t(p(e),2);f(n,{children:(s,d)=>{l();var a=$();g(()=>y(a,ke)),o(s,a)},$$slots:{default:!0}}),o(r,e)},$$slots:{default:!0}});var oe=t(re,2);u(oe,{children:(r,h)=>{var e=tt();l(2),o(r,e)},$$slots:{default:!0}});var ue=t(oe,2);return u(ue,{children:(r,h)=>{var e=rt();l(2),o(r,e)},$$slots:{default:!0}}),k(V),o(se,C),$e(w,"lectureTitle",b),pe(le)}export{ht as component};
