import BtcLean.Impl.ISA.RV64.SegwitHashBlocks
import BtcLean.Impl.ISA.RV64.SegwitSerializer
import BtcLean.Impl.ISA.RV64.SegwitWiden
import BtcLean.Impl.ISA.WitnessPreimage

/-!
  # calcWitnessSignatureHashRaw of btcd on RV64

  The function allocates 32 bytes, hashes the BIP143 message with DoubleHashRaw
  and returns the bytes as a slice. The theorem covers every index that names
  an input. The digest, the scratch objects and the closures are the only other
  objects that it allocates.

  Checked claims:
  * The returned slice is new and holds the double hash of `witnessV0Preimage`
    for the script code that btcd derives from its argument.
  * The error result is nil, and the function writes only its own stack area and
    the argument slots of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.SegwitHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Segwit (Fields Holds Avoid Args Env Hashed)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee i : Nat}
  {I : Word → Prop} {start : Memory} {v : Args} {raw : List UInt8} {s : State}

/-- A bound for the heap that DoubleHashRaw and the serializer use. -/
def hashing (H : GoHeap) (fee : Nat) : Nat := H.charge 120 + fee + Segwit.total H fee + fee

/-- The hash that the function returns. -/
def digest (start : Memory) (v : Args) (raw : List UInt8) (i : Nat) : List UInt8 :=
  Sha256.sha256d (witnessV0Preimage (WitnessScriptCode.expand raw) (UInt64.ofBitVec v.amount)
    (TxRead.body start v.tx) i v.hashType)

/-- For an index that names an input, this is the signature hash of the
specification. -/
theorem digest_eq (env : Env p lib H depth I start e fee v raw i) :
    digest start v raw i = (witnessV0Body (WitnessScriptCode.expand raw) (UInt64.ofBitVec v.amount)
      (TxRead.body start v.tx) i v.hashType).val := by
  rw [witnessV0Body, ite_eq_left (by rw [TxRead.body_inputs]; exact env.index.2)]
  rfl

/-- The function returns the BIP143 signature hash. -/
theorem run (env : Env p lib H (depth - 432) I start e fee v raw i) (hashed : Hashed start v)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash)) (deep : 432 ≤ depth)
    (frame : GoFrame p H ⟨s.regs 2, depth, 72⟩ (s.regs 27) I start s.mem) (pc : s.pc = here)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (passes : Passes v s.regs)
    (cached : writerAssert.Cached p H s.mem) (room : H.charge 32 + hashing H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ ∃ o, t.regs 10 = o ∧ t.regs 11 = 32 ∧ t.regs 12 = 32 ∧
      t.regs 13 = 0 ∧ t.regs 14 = 0 ∧ GoOwned p H ⟨s.regs 2, depth, 72⟩ I o 32 t.mem ∧
      (∀ j, j < 32 → ¬H.live s.mem (o + word j)) ∧
      ShaReply.argument t.mem o 32 = digest start v raw i ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 64)] (H.charge 32 + hashing H fee)
        s.mem t.mem) s := by
  obtain ⟨sp, base⟩ : ∃ sp, sp = s.regs 2 - word 128 := ⟨_, rfl⟩
  have stack : s.regs 2 = sp + 128 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  have inner : GoFrame p H ⟨sp, depth - 128, 200⟩ (s.regs 27) I start s.mem := by
    rw [base]
    exact frame.callee (k := 128) (d := depth - 128) (top := 200) (by dsimp only; omega)
      (by decide : 200 ≤ 128 + 72) rfl
  have first : Kept p H sp (s.regs 27) (depth - 128) I start s.mem [] 0 s.mem :=
    ⟨inner, .refl, fun _ mem => (by cases mem), fun _ mem => (by cases mem), cached⟩
  have guard : (readLE s.mem (s.regs 27 + 16) 8).toNat < (sp + 128).toNat := by
    have bound := inner.bound
    have top := (inner.held.base inner.held.write).1
    dsimp only at bound top
    rw [inner.read inner.guard.2.2, BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  have count := env.header 16 8 (by decide) (.inr rfl) rfl
  have inside : v.index.toInt ≤ (readLE start (v.tx + 16) 8 + -1).toInt := by
    have lt := env.index.2
    have few := env.tx.ins.1
    have same : (readLE start (v.tx + 16) 8).toNat = TxRead.count start (v.tx + 8) := by
      rw [TxRead.count, BitVec.add_assoc]
      rfl
    have num : v.index.toNat = i := by
      rw [env.index.1, word, BitVec.toNat_ofNat]
      omega
    have less : (readLE start (v.tx + 16) 8 + -1).toNat = TxRead.count start (v.tx + 8) - 1 := by
      rw [BitVec.toNat_add, same, show (-1 : Word).toNat = 2 ^ 64 - 1 by decide]
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
    omega
  refine .block (enter (r := s.regs) first code stack rfl passes guard count inside |> from_pc pc)
    fun t ⟨⟨tpc, t1, t2, t27, t10⟩, ht⟩ => ?_
  refine .block (GoType.jump (r := t.regs) (m := t.mem) (env.jump.now ht.frame) env.jump.1
    |> from_pc tpc) fun u ⟨upc, u1, u2, u27, u10, um⟩ => ?_
  have enter := ht.frame.enter (d := e) (top := 16) (by have := env.nested; dsimp only; omega)
    (by decide : 16 ≤ 200)
  refine (env.makes .hash I start u ⟨upc, by rw [um]; exact env.object.now ht.frame,
    by rw [u1, t1]; decide, by rw [u2, u27, t2, t27, um]; exact enter⟩ (u10.trans t10)
    (by rw [um]; exact (env.types .hash).now ht.frame) (env.types .hash).1
    (by rw [um]; have := ht.effect.grown.room; change H.charge 32 ≤ _; omega)).run
    fun w ⟨⟨wpc, w2, w27⟩, _, read, write, free, live, _, made⟩ => ?_
  rw [um] at free made
  rw [u2, t2] at w2 made
  rw [u27, t27] at w27
  rw [u1, t1] at wpc
  obtain ⟨o, w10⟩ : ∃ o, o = w.regs 10 := ⟨_, rfl⟩
  rw [← w10] at read write free live
  have hw := ht.step (rs := [(8, 8)]) made (of_decide_eq_true rfl) (by decide)
  have own : GoOwned p H ⟨sp, depth - 128, 200⟩ I o 32 w.mem := .fresh ht.frame read write free live
  have old (j : Nat) (hj : j < 32) : ¬H.live s.mem (o + word j) := fun was =>
    free j hj (ht.effect.grown.live _ was)
  refine .block (build (r := w.regs) { hw with effect := .refl (rs := area sp) } code w2 w27
    |> from_pc wpc) fun x ⟨⟨xpc, x1, x2, x27, x10⟩, hx⟩ => ?_
  -- The nested call of DoubleHashRaw.
  have own := own.after hx.effect.grown
  have hf := hx.frame
  have nest := env.nested
  obtain ⟨b, low⟩ : ∃ b, b = sp - word 104 := ⟨_, rfl⟩
  have deep' := hf.held.deep
  dsimp only at deep'
  have num : b.toNat = sp.toNat - 104 := by rw [low]; exact StackArea.below_nat (by omega)
  have up : sp = b + 104 := by rw [low]; exact (BitVec.sub_add_cancel _ _).symm
  have span : Span p.readable (sp + 48) 72 :=
    hf.held.high hf.held.read (off := 48) (n := 72) (by decide : 48 + 72 ≤ 200)
  have inner := hf.nest (k := 104) (d := depth - 232) (top := 152) 48 72 (by dsimp only; omega)
    (by decide) (by decide : 48 + 72 ≤ 200) rfl
  change GoFrame p H ⟨sp - word 104, depth - 232, 152⟩ _ (fun x => I x ∨ Near (sp + 48) 72 x) _ _
    at inner
  rw [← low] at inner
  have access : (sp + 48).toNat % 8 = 0 ∧ Span p.readable (sp + 48) 72 ∧
      Span (fun x => I x ∨ Near (sp + 48) 72 x) (sp + 48) 72 :=
    ⟨(hx.get (q := 48) (k := 8) (by decide)).1, span, (Near.span span).mono fun _ => .inr⟩
  have captured : v.Captured x.mem (sp + 48) := by
    have at_ (off k : Nat) (y : Word) (mem : (48 + off, k, y) ∈ closure v) :
        readLE x.mem (sp + 48 + word off) k = y := by
      rw [BitVec.add_assoc, show (48 : Word) + word off = word (48 + off) from
        (BitVec.ofNat_add 48 off).symm]
      exact hx.holds _ (.tail _ (.tail _ mem))
    refine ⟨at_ 8 8 _ ?_, at_ 16 4 _ ?_, at_ 24 8 _ ?_, at_ 32 8 _ ?_, at_ 40 8 _ ?_, at_ 48 8 _ ?_,
      at_ 56 8 _ ?_, at_ 64 8 _ ?_⟩ <;> (unfold closure; field_mem)
  have serial := Segwit.serializes (depth := depth - 232)
    (by rw [show depth - 232 - 200 = depth - 432 by omega]; exact env.widen hf)
    (env.hashed hf hashed)
    (by omega) access captured
  rw [env.body hf] at serial
  have arg : (sp + 48).toNat % 8 = 0 ∧ Span p.readable (sp + 48) 8 ∧
      Span (fun x => I x ∨ Near (sp + 48) 72 x) (sp + 48) 8 :=
    ⟨access.1, by simpa using access.2.1.field 0 8 (by decide),
      by simpa using access.2.2.field 0 8 (by decide)⟩
  have entry : readLE x.mem (sp + 48) 8 = Segwit.here :=
    hx.holds (48, 8, Segwit.here) (.tail _ (.tail _ (.head _)))
  have small : (witnessV0Preimage (WitnessScriptCode.expand raw) (UInt64.ofBitVec v.amount)
      (TxRead.body start v.tx) i v.hashType).length < 2 ^ 61 := by
    have a := WitnessScriptCode.preimage_length (WitnessScriptCode.expand raw)
      (UInt64.ofBitVec v.amount) (TxRead.body start v.tx) i v.hashType
    have b := WitnessScriptCode.expand_length raw
    have c := env.size.2.2
    omega
  unfold hashing at room ⊢
  have left : H.charge 120 + fee + Segwit.total H fee + fee ≤ H.room x.mem := by
    have a := hw.effect.grown.room
    have b := hx.effect.grown.room
    change _ + (0 + H.charge 32) ≥ _ at a
    omega
  refine .bind (HashDriver.run (f := Segwit.here) (sp := b) (depth := depth - 232) (start := x.mem)
    (fun t mem => (env.driver t mem).widen hf) (fun t mem => (env.tables t mem).widen hf) inner xpc
    (x2.trans up) x27 (by rw [← up, num]; omega) (by rw [x1]; decide) hx.cached env.makes env.sha
    (by omega) (by rw [x10]; exact arg) (by rw [x10]; exact entry) (by decide)
    (by rw [x10]; exact serial) small left) fun y ⟨ypc, y2, y27, result, effect⟩ => ?_
  have lifted : GoEffect p writerAssert H sp [(sp + word 8, 40)]
      (H.charge 120 + fee + Segwit.total H fee + fee) x.mem y.mem := by
    refine hf.lift (k := 104) (by dsimp only; omega) (by rw [← low]; exact effect) fun r mem => ?_
    simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (by rw [← low]; exact .refl _)
    refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
    rw [show b + 112 = sp + word 8 by rw [up, BitVec.add_assoc]; rfl]
    exact .refl _
  have own := own.after lifted.grown
  have hy := Kept.step { hx with effect := hw.effect.trans hx.effect } (rs := [(8, 40)]) lifted
    (of_decide_eq_true rfl) (by decide)
  rw [x1] at ypc
  rw [x2] at y2
  refine Served.block (copy (r := y.regs) hy code y2 y27
    (hy.holds (120, 8, w.regs 10) (.tail _ (.head _)))
    (by rw [← w10]; exact own) |> from_pc ypc) fun z ⟨zpc, z2, z27, moved⟩ => ?_
  rw [← w10] at moved
  have writes : Changes [(o, 32)] y.mem z.mem := .framed moved.1 (List.mem_singleton_self _)
  have hz := hy.object own old writes
  have own := own.after (own.own (C := writerAssert) (rs := [(o, 32)]) (List.mem_singleton_self _)
    writes).grown
  refine Served.block (leave (r := z.regs) hz code z2 z27
    (hz.holds (120, 8, w.regs 10) (.tail _ (.head _)))
    (hz.holds (0, 8, s.regs 1) (.head _)) even |> from_pc zpc)
    fun k ⟨kpc, k2, k27, k10, k11, k12, k13, k14, km⟩ => .done ⟨⟨kpc, k2.trans stack.symm, k27⟩,
      o, k10.trans w10.symm, k11, k12, k13, k14, ?_, old, ?_, ?_⟩
  · rw [km]
    exact .fresh frame own.read own.write old fun j hj => (own.safe.2 j hj).live
  · rw [km]
    refine (HashDriver.copied moved).trans ?_
    rw [show sp + 8 = b + 112 by rw [up, BitVec.add_assoc]; rfl]
    exact result
  rw [km]
  have whole := hz.effect
  rw [base] at whole
  refine (frame.lift (k := 128) (by dsimp only; omega) whole fun r mem => ?_).weaken
    (by change 0 + H.charge 32 + 0 + _ ≤ _; omega)
  simp only [area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
  rw [← base, stack, BitVec.add_assoc]
  exact .refl _

end BtcLean.Impl.ISA.RV64.SegwitHash
