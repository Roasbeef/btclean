import BtcLean.Impl.ISA.LoopOnStack

/-!
  # The rules of the hash opcodes on the main stack

  Checked claims:
  * OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160 and OP_HASH256 replace the top
    item with its hash. They use nothing but the main stack.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.ISA.Loop (OnStack)
open BtcLean.Script BtcLean.Script.Interpreter

variable {ctx : Context}

/-- The rule of a hash opcode on the main stack. -/
def hashStack (hash : List UInt8 → List UInt8) :
    List (List UInt8) → Except ScriptError (List (List UInt8))
  | [] => .error .invalidStackOperation
  | x :: rest => .ok (hash x :: rest)

/-- The rule of a hash opcode only uses the main stack. -/
theorem hash_rule {hash : List UInt8 → List UInt8} (st : ExecState) :
    hashTop hash st = (hashStack hash st.stack).map fun s => { st with stack := s } := by
  unfold hashTop hashStack
  cases st.stack <;> rfl

/-- OP_RIPEMD160 only uses the main stack. -/
theorem ripemd160_stack : OnStack ctx 0xa6 fun _ => hashStack Ripemd160.ripemd160 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_SHA1 only uses the main stack. -/
theorem sha1_stack : OnStack ctx 0xa7 fun _ => hashStack Sha1.sha1 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_SHA256 only uses the main stack. -/
theorem sha256_stack : OnStack ctx 0xa8 fun _ => hashStack Sha256.sha256 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_HASH160 only uses the main stack. -/
theorem hash160_stack : OnStack ctx 0xa9 fun _ => hashStack Hash160.hash160 :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

/-- OP_HASH256 only uses the main stack. -/
theorem hash256_stack : OnStack ctx 0xaa fun _ => hashStack Sha256.sha256d :=
  ⟨rfl, fun _ _ st => hash_rule st⟩

end BtcLean.Impl.ISA.Handler
