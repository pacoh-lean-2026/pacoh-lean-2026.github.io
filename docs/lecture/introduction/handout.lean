--- snippet Eval
#eval 1 + 2 + 3
--- snippet String
#eval "11" ++ "22"
#eval s!"{1 + 1} = 2"
--- snippet List
#eval ["a"] ++ ["string", "list"]
--- snippet Function
def mystery x := 2 * x
#eval mystery 123
--- snippet Inline Function
#eval (λ x => 2 * x) 123
--- snippet Higher-Order Function
def square (x : Nat) (f : Nat → Nat) := f (f x)
#eval square 5 $ λ x => x + x
--- snippet Conditional
#eval 1 + 1 == 3
#eval if 1 + 1 == 2 then "True" else "False"
--- snippet Namespace
namespace Mystery
def f x := x ++ "..."
end Mystery

#eval Mystery.f "Ping "
open Mystery
#eval f "Pong "
--- snippet Types
#check f
#check (f)
--- snippet Type of Types
#check String
#check Type
--- snippet Inspecting Source
#check String.length
