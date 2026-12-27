import BtcLean.Impl.ISA.Spend.SerializerInputs
import BtcLean.Impl.ISA.X86.WireBodyLoops

/-!
  # The input loop of the transaction serializer on x86-64

  Checked claims:
  * One round appends the next input.
  * From any position, the loop reaches its exit with all inputs written.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Body

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port Sink)

set_option maxRecDepth 32768

/-- The state at the test of the input loop, at position `j`. -/
def AtInput (p : Permissions) (H : GoHeap) (w : Port) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (tx b link : Word) (msg : List UInt8) (j : Nat)
    (s : State) : Prop :=
  Runs (here + 404) sp g s ∧
    Loop tx (readLE start (tx + 8) 8) (TxRead.count start (tx + 8)) j s ∧
    Bench p H layout w sp g depth I start first (inputs w tx b link (readLE start (tx + 8) 8)
      (TxRead.count start (tx + 8))) 0 (msg ++ SerializerInputs.bytes (TxRead.body start tx) j)
      s.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b tx link : Word}
  {d fee : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}
  {post : State → Prop}

/-- One round of the input loop appends the next input. -/
theorem input_step {j : Nat}
    (at_ : AtInput p H w sp g (216 + d) I start first tx b link msg j s)
    (needs : Needs p lib H d fee I start) (plain : w.kind = .digest) (whole : Tx p I start tx)
    (own : (b, 8) ∈ w.owns)
    (lt : j < TxRead.count start (tx + 8)) (short : msg.length < 2 ^ 59) :
    Served p lib (AtInput p H w sp g (216 + d) I start first tx b link msg (j + 1)) s := by
  obtain ⟨run, loop, bench⟩ := at_
  have user := needs.user
  have fee := Sink.free plain
  have code := needs.code (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody) (by simp [texts])
  have writer := needs.code (btcdAMD64WriteTxInBufBase, btcdAMD64WriteTxInBuf) (by simp [texts])
  have some' : 8 ≤ 216 + d := by omega
  have calls : 8 + (208 + d) ≤ 216 + d := by omega
  have size : (TxRead.body start tx).inputs.val.length = TxRead.count start (tx + 8) :=
    TxRead.table_length
  have active : j < (TxRead.body start tx).inputs.val.length := size ▸ lt
  have item : (TxRead.body start tx).inputs.val[j] =
      TxRead.input start (TxRead.entry start (tx + 8) j) := TxRead.table_get active
  have unlock := SerializerSize.unlock active
  rw [item] at unlock
  have width : (TxRead.input start (TxRead.entry start (tx + 8) j)).scriptSig.code.val.length =
      TxRead.count start (TxRead.entry start (tx + 8) j + 40) := List.length_ofFn
  have prior := SerializerSize.inputs_prefix (body := TxRead.body start tx) (n := j + 1)
  have total := whole.short
  have joined : msg ++ SerializerInputs.bytes (TxRead.body start tx) j ++
      Codec.encode (TxRead.input start (TxRead.entry start (tx + 8) j)) =
        msg ++ SerializerInputs.bytes (TxRead.body start tx) (j + 1) := by
    rw [List.append_assoc, ← item, ← SerializerInputs.step active]
  have small : TxRead.count start (TxRead.entry start (tx + 8) j + 40) < 2 ^ 32 := by omega
  refine Served.block (inputCall bench code user some' run loop lt whole.inputs whole
    (whole.spans.ins.field (8 * j) 8 (by omega))) fun t ⟨m, h, at_, args⟩ => ?_
  refine (input_run (at_.enter h.kept.frame writer calls (by decide) (by decide)) needs.codes
    (needs.serves plain) le_rfl (h.lend at_ calls (by decide)) own args (whole.spans.input j lt)
    (whole.spans.unlock j lt) (whole.full.unlock j lt).1 small
    (Sink.wide plain (by
      refine (congrArg List.length joined).trans_lt ?_
      rw [List.length_append]
      omega)) (by omega)).bind fun u wrote => ?_
  have h := (h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)).weaken
    (more := 0) (by omega)
  refine Served.block (inputNext h code user (at_.back wrote.1) wrote.2.1)
    fun v ⟨run, loop, h⟩ => .done ⟨run, loop, ?_⟩
  exact joined ▸ h

/-- From any position the loop writes all remaining inputs. -/
theorem inputs_run {j : Nat} {s : State}
    (at_ : AtInput p H w sp g (216 + d) I start first tx b link msg j s)
    (needs : Needs p lib H d fee I start) (plain : w.kind = .digest) (whole : Tx p I start tx)
    (own : (b, 8) ∈ w.owns)
    (le : j ≤ TxRead.count start (tx + 8)) (short : msg.length < 2 ^ 59) :
    Served p lib (AtInput p H w sp g (216 + d) I start first tx b link msg
      (TxRead.count start (tx + 8))) s := by
  by_cases lt : j < TxRead.count start (tx + 8)
  · exact (input_step at_ needs plain whole own lt short).bind fun t again =>
      inputs_run again needs plain whole own lt short
  obtain rfl : j = TxRead.count start (tx + 8) := by omega
  exact .done at_
termination_by TxRead.count start (tx + 8) - j
decreasing_by omega

end BtcLean.Impl.ISA.X86.Wire.Body
