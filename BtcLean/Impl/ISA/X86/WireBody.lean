import BtcLean.Impl.ISA.X86.WireBodyInputs
import BtcLean.Impl.ISA.X86.WireBodyOutputs

/-!
  # The transaction serializer on x86-64

  btcEncode writes a transaction without witness data to a SHA-256 digest.

  Checked claims:
  * Every run from the entry appends the stripped serialization of the
    transaction and returns a nil error. The numbers of inputs and outputs and
    the scripts are arbitrary.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port Sink)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b tx link : Word}
  {depth d fee : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

namespace Body

/-- The routine writes the version and the number of inputs. -/
theorem inputs_open
    (bench : Bench p H layout w sp g (216 + d) I start first [(120, 8, link)] 0 msg s.mem)
    (run : Runs here (sp + word 120) g s) (needs : Needs p lib H d fee I start)
    (plain : w.kind = .digest)
    (args : Args w b tx s) (whole : Tx p I start tx) (own : (b, 8) ∈ w.owns)
    (short : msg.length < 2 ^ 59) :
    Served p lib (AtInput p H w sp g (216 + d) I start first tx b link msg 0) s := by
  have user := needs.user
  have fee := Sink.free plain
  have code := needs.code (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody) (by simp [texts])
  have writer := needs.code (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf)
    (by simp [texts])
  have some' : 8 ≤ 216 + d := by omega
  have calls : 8 + (48 + d) ≤ 216 + d := by omega
  have four : (Codec.encode (TxRead.body start tx).version).length = 4 :=
    encodeBitVecLE_length 4 _
  refine Served.block (enter bench code user run args) fun t ⟨run, args, h⟩ => ?_
  refine Served.block (save h code user run args) fun t ⟨run, args, h⟩ => ?_
  refine Served.block (version (v := (TxRead.body start tx).version) h code user
    (needs.serves plain) some' run own
    args whole Tx.version) fun y ⟨m, h, at_, y0, y3, y1, y7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 4) (by decide)
  refine h.write (input := Codec.encode (TxRead.body start tx).version) (needs.serves plain) at_
    (by omega) (by decide) y0 y3 (by rw [y1, four]; rfl) (by rw [y7, four]; decide)
    (by rw [four]; exact source) (by rw [four]; exact apart) (stored_argument stored (by omega))
    (Sink.wide plain (by rw [four]; omega)) (by omega) (by omega) (of_decide_eq_true rfl)
    (by decide) fun z run z3 h => ?_
  refine Served.block (inputCount h code user some' run z3 whole) fun u ⟨m, h, at_, args⟩ => ?_
  refine (compact_run (at_.enter h.kept.frame writer calls (by decide) (by decide)) needs.codes
    (needs.serves plain) le_rfl (h.lend at_ calls (by decide)) own args
    (whole.inputs.trans (by decide))
    (Sink.wide plain (by
      have := count_most (n := TxRead.count start (tx + 8)) (whole.inputs.trans (by decide))
      rw [List.length_append, List.length_append, four]
      omega)) (by omega)).bind fun x wrote => ?_
  have h := (h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)).weaken
    (more := 0) (by omega)
  refine Served.block (inputStart h code user (at_.back wrote.1) wrote.2.1 whole)
    fun v ⟨run, loop, h⟩ => .done ⟨run, loop, ?_⟩
  have size : (TxRead.body start tx).inputs.val.length = TxRead.count start (tx + 8) :=
    TxRead.table_length
  rwa [SerializerInputs.start, size, ← List.append_assoc]

/-- After the last input the routine writes the number of outputs. -/
theorem outputs_open
    (at_ : AtInput p H w sp g (216 + d) I start first tx b link msg
      (TxRead.count start (tx + 8)) s)
    (needs : Needs p lib H d fee I start) (plain : w.kind = .digest) (whole : Tx p I start tx)
    (own : (b, 8) ∈ w.owns)
    (short : msg.length < 2 ^ 59) :
    Served p lib (AtOutput p H w sp g (216 + d) I start first tx b link msg 0) s := by
  obtain ⟨run, loop, h⟩ := at_
  have user := needs.user
  have fee := Sink.free plain
  have code := needs.code (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody) (by simp [texts])
  have writer := needs.code (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf)
    (by simp [texts])
  have some' : 8 ≤ 216 + d := by omega
  have calls : 8 + (48 + d) ≤ 216 + d := by omega
  have prior := SerializerSize.inputs_prefix (body := TxRead.body start tx)
    (n := TxRead.count start (tx + 8))
  have total := whole.short
  refine Served.block (outputCount h code user some' run loop whole) fun u ⟨m, h, at_, args⟩ => ?_
  refine (compact_run (at_.enter h.kept.frame writer calls (by decide) (by decide)) needs.codes
    (needs.serves plain) le_rfl (h.lend at_ calls (by decide)) own args
    (whole.outputs.trans (by decide))
    (Sink.wide plain (by
      have := count_most (n := TxRead.count start (tx + 32)) (whole.outputs.trans (by decide))
      rw [List.length_append, List.length_append]
      omega)) (by omega)).bind fun x wrote => ?_
  have h := (h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)).weaken
    (more := 0) (by omega)
  refine Served.block (outputStart h code user (at_.back wrote.1) wrote.2.1 whole)
    fun v ⟨run, loop, h⟩ => .done ⟨run, loop, ?_⟩
  have size : (TxRead.body start tx).outputs.val.length = TxRead.count start (tx + 32) :=
    TxRead.table_length
  have every : (TxRead.body start tx).inputs.val.length = TxRead.count start (tx + 8) :=
    TxRead.table_length
  have joined : msg ++ SerializerOutputs.bytes (TxRead.body start tx) 0 =
      msg ++ SerializerInputs.bytes (TxRead.body start tx) (TxRead.count start (tx + 8)) ++
        CompactSize.encode (UInt64.ofNat (TxRead.count start (tx + 32))) := by
    have counted : Codec.encode (TxRead.body start tx).inputs =
        CompactSize.encode (UInt64.ofNat (TxRead.body start tx).inputs.val.length) ++
          encodeElems (TxRead.body start tx).inputs.val := rfl
    rw [SerializerOutputs.start, SerializerInputs.bytes, size, ← every, List.take_length, counted]
    simp only [List.append_assoc]
  rwa [joined]

end Body

/-- Every run from the entry appends the stripped serialization. -/
theorem body_run
    (enter : GoEnter p H depth 64 Body.here btcdAMD64TxEncodeBody I start s)
    (needs : Needs p lib H d fee I start) (plain : w.kind = .digest) (deep : 336 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Body.Args w b tx s) (whole : Tx p I start tx) (short : msg.length < 2 ^ 59) :
    Served p lib (Wrote p H w 56 0 (msg ++ Codec.encode (TxRead.body start tx)) s) s := by
  have user := needs.user
  have fee := Sink.free plain
  have code := needs.code (btcdAMD64TxEncodeBodyBase, btcdAMD64TxEncodeBody) (by simp [texts])
  have some' : 8 ≤ 216 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Body.layout) (d := 216 + d) enter desk
    (show 120 + (216 + d) ≤ depth by omega) (by decide)
  refine (Body.inputs_open bench run needs plain args whole own short).bind fun t at_ => ?_
  refine (Body.inputs_run at_ needs plain whole own (Nat.zero_le _) short).bind fun t at_ => ?_
  refine (Body.outputs_open at_ needs plain whole own short).bind fun t at_ => ?_
  refine (Body.outputs_run at_ needs plain whole own (Nat.zero_le _) short).bind fun t at_ => ?_
  obtain ⟨run, loop, h⟩ := at_
  have four : (Codec.encode (TxRead.body start tx).lockTime).length = 4 :=
    encodeBitVecLE_length 4 _
  have prior := SerializerSize.outputs_prefix (body := TxRead.body start tx)
    (n := TxRead.count start (tx + 32))
  have total := whole.short
  refine Served.block (Body.lockTime (v := (TxRead.body start tx).lockTime) h code user
    (needs.serves plain) some' run loop own whole Tx.lockTime)
    fun y ⟨m, h, at_, y0, y3, y1, y7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 4) (by decide)
  refine h.write (input := Codec.encode (TxRead.body start tx).lockTime) (needs.serves plain) at_
    (by omega) (by decide) y0 y3 (by rw [y1, four]; rfl) (by rw [y7, four]; decide)
    (by rw [four]; exact source) (by rw [four]; exact apart) (stored_argument stored (by omega))
    (Sink.wide plain (by rw [List.length_append, four]; omega)) (by omega) (by omega)
    (of_decide_eq_true rfl) (by decide) fun z run z3 h => ?_
  have every : (TxRead.body start tx).outputs.val.length = TxRead.count start (tx + 32) :=
    TxRead.table_length
  rw [List.append_assoc, ← every, SerializerOutputs.complete] at h
  exact Served.block (Body.leave h code user enter.canonical run z3)
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ h.weaken (by omega)) run q0)

end BtcLean.Impl.ISA.X86.Wire
