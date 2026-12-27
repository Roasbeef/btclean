import BtcLean.Impl.ISA.RV64.ScriptHashShared

/-!
  # The state at the OP_CHECKSIG of a key-hash script on RV64

  A key-hash script is the third script of the engine for P2SH and for a
  version-zero witness program. The first four opcodes run in the same way in
  both cases. Only the signature check differs.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The key-hash script has run up to OP_CHECKSIG, and the key matches the
commitment. The inputs `J` contain the inputs `I` at the start of the script. -/
structure AtSign (p : Permissions) (H : GoHeap) (I J : Word → Prop) (m heap : Memory)
    (old g vm arr main ra data cap : Word) (bytes sig key : List UInt8) (slices : SigParse.Args)
    (depth d ordinal count left : Nat) (t : State) : Prop where
  /-- All inputs stay inputs. -/
  wide : ∀ x, I x → J x
  /-- They are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- The premises of the loop. -/
  world : World p H J heap old g vm arr main depth
  /-- The script. -/
  script : ParseInput p J heap old g data cap bytes
  /-- The loop calls Step at the last opcode. -/
  ready : PushReady (Wide H J old) heap old vm main ra g data 2 bytes 24 cap.toNat (d + 2)
    ordinal count t
  /-- The opcode count is low. -/
  limit : count < 201
  /-- The arguments of NewEngine and the witness program are unchanged. -/
  field : ∀ off n, off + n ≤ 104 ∨ 384 ≤ off ∧ off + n ≤ 440 →
    readLE t.mem (vm + word off) n = readLE m (vm + word off) n
  /-- The engine has three scripts, and no OP_CODESEPARATOR was run. -/
  scripts : readLE t.mem (vm + word 128) 8 = arr ∧ readLE t.mem (vm + word 136) 8 = 3 ∧
    readLE t.mem (vm + word 168) 8 = 0
  /-- The script list. -/
  list : Span J arr 96 ∧ Span p.readable arr 96 ∧ arr.toNat % 8 = 0 ∧
    NewEngine.SliceAt heap (arr + 48) data (word bytes.length) cap
  /-- The key is the top item. -/
  keyItem : NewEngine.SliceAt t.mem (StackPush.slot main (d + 1)) slices.key (word key.length)
    (word slices.keyCap)
  /-- The signature is below it. -/
  sigItem : NewEngine.SliceAt t.mem (StackPush.slot main d) slices.sig (word sig.length)
    (word slices.sigCap)
  /-- The heap has room for the rest of the run. -/
  room : left ≤ H.room heap

end BtcLean.Impl.ISA.RV64.ScriptHash
