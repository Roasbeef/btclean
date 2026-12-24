import BtcLean.Impl.ISA.Spend.SigningHash
import BtcLean.Impl.ISA.X86.LegacyDeliver
import BtcLean.Impl.ISA.X86.LegacyPrepare
import BtcLean.Impl.ISA.X86.SeparatorRun

/-!
  # The legacy signature hash of btcd on x86-64

  This joins the steps of calcSignatureHash into one run. The script code, the
  transaction, the input and the hash type are arbitrary, and so are all
  addresses.

  Checked claims:
  * Every run from the entry returns the legacy signature hash as the Script
    interpreter defines it. The script code must parse, because btcd and
    Bitcoin Core differ on a separator before a truncated push.
  * The runtime calls and the double hash are library calls with stated
    contracts.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.Spend.TxRead (body count Spans Sized)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx src : Word}
  {depth fee index cap : Nat} {I : Word → Prop} {start mem : Memory} {method : UInt8}
  {code : List UInt8} {s : State}

/-- What one call takes from the heap at most: a buffer for the filtered
script, the transaction copy, the result and the hash call. -/
def charge (H : GoHeap) (fee size : Nat) (m : Memory) (tx : Word) : Nat :=
  H.charge size + (Clone.charge H m tx + (H.charge 32 + fee))

/-- The transaction copy costs the same after steps that keep the transaction. -/
private theorem charge_kept {P : Word → Prop} {m heap : Memory}
    (same : ∀ x, P x → heap x = m x) (spans : Spans P m tx) :
    count heap (tx + 8) = count m (tx + 8) ∧ count heap (tx + 32) = count m (tx + 32) ∧
      Clone.charge H heap tx = Clone.charge H m tx := by
  have eq := spans.body same
  have ins := congrArg (fun b : TxBody => b.inputs.val.length) eq
  have outs := congrArg (fun b : TxBody => b.outputs.val.length) eq
  simp only [Spend.TxRead.body_inputs, Spend.TxRead.body_outputs] at ins outs
  exact ⟨ins, outs, by rw [Clone.charge, Clone.charge, ins, outs]⟩

/-- The number of outputs in the header. -/
private theorem many (m : Memory) (tx : Word) :
    readLE m (tx + 40) 8 = word (count m (tx + 32)) := by
  rw [count, BitVec.add_assoc, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- The base type in the register is the one of the interpreter. -/
private theorem kind_eq (method : UInt8) :
    kindOf method &&& 31 = 3 ↔ isSingle method.toUInt32 = true := by
  rw [← kind_single]
  generalize kindOf method = kind
  constructor <;> intro h
  · rw [h]
    rfl
  bv_decide

/-- The case of SIGHASH_SINGLE without an output. -/
private theorem fixed (needs : Needs p lib H depth fee I start)
    (h : Kept p H layout sp g depth I start mem [(240, 8, link)] 0 s.mem)
    (run : Runs here (sp + word 240) g s) (kind : (s.regs 7).truncate 32 = kindOf method)
    (txAt : s.regs 6 = tx) (indexAt : s.regs 8 = word index)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ mem) mem tx)
    (valid : index < count mem (tx + 8))
    (missing_ : isSingle method.toUInt32 = true ∧ count mem (tx + 32) ≤ index)
    (back : link.toNat < 2 ^ 47) (room : H.charge 32 ≤ H.room mem) :
    Served p lib (fun t => Runs link (sp + word 248) g t ∧ Hashed p H one t.regs mem t.mem ∧
      Kept p H layout sp g depth I start mem [] (H.charge 32) t.mem) s := by
  obtain ⟨d, deep, makes⟩ := needs.makes
  have some' := needs.deep
  have few := spans.ins.1
  have few' := spans.outs.1
  refine Served.block (missing h needs.code needs.user some' run kind txAt indexAt
    (Reads.source spans.header) (many mem tx) (by omega) (by omega)
    ((kind_eq method).mpr missing_.1) missing_.2) fun t ⟨q, kq, at_, type⟩ => ?_
  refine Kept.make makes kq at_ needs.make deep (canonical (k := 87) (by decide)) needs.type type
    (by change 0 + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun u run k own fresh => ?_
  change GoOwned p H _ I (u.regs 0) 32 u.mem at own
  refine Served.block (giveOne k needs.code needs.user back run rfl own fresh.free)
    fun v ⟨run, v0, v3, v1, mem_, k1⟩ => .done ⟨run, ⟨v3, v1, ?_, ?_⟩, ?_⟩
  · rw [v0, mem_]
    exact one_stored fresh.zero
  · have grown := own.own (C := writerAssert) (rs := [(u.regs 0, 32)]) (List.mem_singleton_self _)
      (Changes.store (off := 0) (width := 1) (List.mem_singleton_self _) (by decide)
        (BitVec.add_zero _).symm u.mem 1)
    rw [v0, mem_]
    exact .of_owned (own.after grown.grown) fresh.free
  exact (k1.forget (l' := []) nofun).weaken (by change 0 + H.charge 32 ≤ _; omega)

/-- The ordinary case. -/
private theorem regular (needs : Needs p lib H depth fee I start)
    (h : Kept p H layout sp g depth I start mem [(240, 8, link)] 0 s.mem)
    (run : Runs here (sp + word 240) g s)
    (given : Separators.Given p H ⟨sp, depth, layout.top⟩ mem src code cap)
    (ptr : s.regs 0 = src) (len : s.regs 3 = word code.length) (capAt : s.regs 1 = word cap)
    (kind : (s.regs 7).truncate 32 = kindOf method) (txAt : s.regs 6 = tx)
    (indexAt : s.regs 8 = word index)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ mem) mem tx) (sized : Sized mem tx)
    (valid : index < count mem (tx + 8))
    (regular : ¬(isSingle method.toUInt32 = true ∧ count mem (tx + 32) ≤ index))
    (cached : writerAssert.Cached p H mem) (back : link.toNat < 2 ^ 47)
    (room : charge H fee code.length mem tx ≤ H.room mem) :
    Served p lib (fun t => Runs link (sp + word 248) g t ∧
      Hashed p H (legacyBody code (body mem tx) index method.toUInt32) t.regs mem t.mem ∧
      Kept p H layout sp g depth I start mem [] (charge H fee code.length mem tx) t.mem) s := by
  obtain ⟨d, deep, filter⟩ := needs.filter
  have some' := needs.deep
  have few := spans.ins.1
  have few' := spans.outs.1
  unfold charge at room ⊢
  refine Served.block (opening h needs.code needs.user some' run kind txAt indexAt
    (Reads.source spans.header) (many mem tx) (by omega) (by omega)
    fun bad => regular ⟨(kind_eq method).mp bad.1, bad.2⟩)
    fun t ⟨q, kq, at_, t0, t3, t1, op⟩ => ?_
  have k0 := kq.entered at_ some'
  have left := k0.effect.grown.room
  refine (Separators.removeSeparators_run (at_.enter kq.frame filter.code (d := 192 + d) deep
    (by decide) (canonical (k := 117) (by decide))) filter le_rfl
    { given with
      source := kq.passes at_ deep (by decide) (kq.source given.source)
      stored := fun i hi => (k0.same given.source i hi).trans (given.stored i hi)
      room := by omega } (t0.trans ptr) (t3.trans len) (t1.trans capAt) op).bind
    fun u ⟨back', out, effect⟩ => ?_
  have k1 := k0.rebase.replied at_ some' effect (of_decide_eq_true rfl) (by decide)
  have script := out.source k0.frame k1 (k0.source given.source)
  have enough := out.enough given.fits given.limit
  have shorter : (removeCodeSeparators code).length < 2 ^ 31 := by
    have bound := given.bound
    rcases out.place with ⟨same, _⟩ | ⟨size, le, ge, _⟩
    · rwa [same]
    omega
  refine Served.block (askCopy k1.rebase needs.code needs.user some' (at_.back back'))
    fun v ⟨q', kq', at', v0⟩ => ?_
  have k2 := kq'.entered at' some'
  have total := k0.join (k1.join k2)
  have same : ∀ x, Reads p H ⟨sp, depth, layout.top⟩ mem x → v.mem x = mem x :=
    fun _ => total.byte
  obtain ⟨ins, outs, cost⟩ := charge_kept (H := H) same spans
  have left := total.effect.grown.room
  refine (prepare needs kq' at' v0 (total.spans spans) enough (by rwa [ins]) (by rwa [outs])
    (by omega)).bind fun w ⟨b, mid, version, time, run, edited, copied, verAt, timeAt⟩ => ?_
  rw [out.len] at edited
  refine (deliver (code := strippedScript code (shorter.trans (by decide))) needs edited run copied
    verAt timeAt (total.spans spans) (sized.kept same spans) (k2.source script)
    (fun i hi => (k2.same script i hi).trans (out.stored i hi)) shorter (by rwa [ins])
    (by rwa [outs]) (total.effect.cached cached) back (by omega)).mono
    fun x ⟨run, hash, k3⟩ => ⟨run, ?_, ?_⟩
  · rw [spans.body same, signed_hash given.parses (shorter.trans (by decide))
      (by rwa [Spend.TxRead.body_inputs]) (by rwa [Spend.TxRead.body_outputs])] at hash
    exact { hash with new := hash.new.before total.effect.grown }
  exact (total.join k3).weaken (by omega)

/-- Every run of calcSignatureHash returns the legacy signature hash. -/
theorem calcSignatureHash_run {d : Nat}
    (enter : GoEnter p H depth 56 here btcdAMD64CalcSignatureHash I start s)
    (needs : Needs p lib H d fee I start) (deep : 240 + d ≤ depth)
    (given : Separators.Given p H ⟨s.regs 4, depth, 56⟩ s.mem src code cap) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word code.length) (capAt : s.regs 1 = word cap)
    (kind : (s.regs 7).truncate 32 = kindOf method) (txAt : s.regs 6 = tx)
    (indexAt : s.regs 8 = word index)
    (spans : Spans (Reads p H ⟨s.regs 4, depth, 56⟩ s.mem) s.mem tx) (sized : Sized s.mem tx)
    (valid : index < count s.mem (tx + 8)) (cached : writerAssert.Cached p H s.mem)
    (room : charge H fee code.length s.mem tx ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Hashed p H (legacyBody code (body s.mem tx) index method.toUInt32) t.regs s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)]
        (charge H fee code.length s.mem tx) s.mem t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 240 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 240 + word 240 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 240 + word 248 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 240 + word 240) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have fits : layout.top ≤ 240 + 56 := by decide
  have spans : Spans (Reads p H ⟨s.regs 4 - word 240, d, layout.top⟩ s.mem) s.mem tx :=
    spans.mono fun _ r => r.callee (k := 240) enter.frame.held deep fits
  by_cases missing : isSingle method.toUInt32 = true ∧ count s.mem (tx + 32) ≤ index
  · unfold charge at room ⊢
    refine (fixed needs kept run kind txAt indexAt spans valid missing enter.canonical
      (by omega)).mono fun t ⟨run, hash, k⟩ => ⟨by rwa [up] at run, ?_, ?_⟩
    · rwa [one_hash missing.1 (by rw [Spend.TxRead.body_outputs]; exact missing.2)]
    exact Kept.close enter (k.weaken (by omega)) low
  refine (regular needs kept run
    { given with source := given.source.callee (k := 240) enter.frame.held deep fits }
    ptr len capAt kind txAt indexAt spans sized valid missing cached enter.canonical room).mono
    fun t ⟨run, hash, k⟩ => ⟨by rwa [up] at run, hash, Kept.close enter k low⟩

end BtcLean.Impl.ISA.X86.Legacy
