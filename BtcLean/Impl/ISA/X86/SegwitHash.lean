import BtcLean.Impl.ISA.WitnessPreimage
import BtcLean.Impl.ISA.X86.SegwitHashBlocks
import BtcLean.Impl.ISA.X86.SegwitSerializer
import BtcLean.Impl.ISA.X86.SegwitWiden

/-!
  # calcWitnessSignatureHashRaw of btcd on x86-64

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

namespace BtcLean.Impl.ISA.X86.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.X86.Segwit (Env)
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
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (deep : 432 ≤ depth)
    (frame : GoFrame p H ⟨s.regs 4, depth, 72⟩ (s.regs 14) I start s.mem)
    (runs : Runs here (s.regs 4) (s.regs 14) s)
    (canonical : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47) (passes : Passes v s.regs)
    (cached : writerAssert.Cached p H s.mem) (room : H.charge 32 + hashing H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ ∃ o, t.regs 0 = o ∧ t.regs 3 = 32 ∧ t.regs 1 = 32 ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0 ∧ GoOwned p H ⟨s.regs 4, depth, 72⟩ I o 32 t.mem ∧
      (∀ j, j < 32 → ¬H.live s.mem (o + word j)) ∧
      ShaReply.argument t.mem o 32 = digest start v raw i ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 64)] (H.charge 32 + hashing H fee)
        s.mem t.mem) s := by
  obtain ⟨sp, base⟩ : ∃ sp, sp = s.regs 4 - word 128 := ⟨_, rfl⟩
  have stack : s.regs 4 = sp + 128 := by rw [base]; exact (BitVec.sub_add_cancel _ _).symm
  have user := env.user
  have inner : GoFrame p H ⟨sp, depth - 128, 200⟩ (s.regs 14) I start s.mem := by
    rw [base]
    exact frame.callee (k := 128) (d := depth - 128) (top := 200) (by dsimp only; omega)
      (by decide : 200 ≤ 128 + 72) rfl
  have first : Kept p H sp (s.regs 14) (depth - 128) I start s.mem
      [(128, 8, readLE s.mem (s.regs 4) 8)] 0 s.mem :=
    ⟨inner, .refl, fun _ mem => (by
        obtain rfl := List.mem_singleton.mp mem
        exact congrArg (readLE s.mem · 8) stack.symm), fun _ mem => (by
        obtain rfl := List.mem_singleton.mp mem
        exact (by decide : 128 + 8 ≤ 200)), cached⟩
  have guard : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 128).toNat := by
    have bound := inner.bound
    have top := (inner.held.base inner.held.write).1
    dsimp only at bound top
    rw [inner.read inner.guard.2.2, BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  have inside : v.index.toInt ≤ (readLE start (v.tx + 16) 8 - 1).toInt := by
    have lt := env.index.2
    have few := env.tx.ins.1
    have same : (readLE start (v.tx + 16) 8).toNat = TxRead.count start (v.tx + 8) := by
      rw [TxRead.count, BitVec.add_assoc]
      rfl
    have num : v.index.toNat = i := by
      rw [env.index.1, word, BitVec.toNat_ofNat]
      omega
    have less : (readLE start (v.tx + 16) 8 - 1).toNat = TxRead.count start (v.tx + 8) - 1 := by
      rw [BitVec.toNat_sub, same, show (1 : Word).toNat = 1 by decide]
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
    omega
  have some' : 8 ≤ depth - 128 := by omega
  refine .block (check first code user (by rw [← stack]; exact runs) passes guard
    (env.header 16 8 (by decide)) inside) fun a ⟨ha, ar, passes⟩ => ?_
  refine .block (enter ha code user some' ar passes) fun u ⟨q, ht, at_, u0⟩ => ?_
  -- The call of the allocator.
  have hidden := at_.hidden ht.frame some'
  have nest := env.nested
  refine (env.makes .hash I start u (at_.enter ht.frame env.object (by omega) (by decide)
    (by decide)) u0 ((env.types .hash).now (at_.frame ht.frame some')) (env.types .hash).1 (by
      have := ht.effect.grown.room
      have := hidden.grown.room
      change H.charge 32 ≤ _
      omega)).run fun w ⟨back, _, read, write, free, live, _, made⟩ => ?_
  have wr := at_.back back
  have made := at_.effect (qs := [(sp, 8)]) ht.frame some' made fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
  have free (j : Nat) (hj : j < 32) : ¬H.live q (w.regs 0 + word j) := fun was =>
    free j hj (hidden.grown.live _ was)
  obtain ⟨o, w0⟩ : ∃ o, o = w.regs 0 := ⟨_, rfl⟩
  rw [← w0] at read write free live
  have hw := ht.step (rs := [(0, 8)]) (by simpa [word] using made) (of_decide_eq_true rfl)
    (by decide)
  have own : GoOwned p H ⟨sp, depth - 128, 200⟩ I o 32 w.mem := .fresh ht.frame read write free live
  have old (j : Nat) (hj : j < 32) : ¬H.live s.mem (o + word j) := fun was =>
    free j hj (ht.effect.grown.live _ was)
  refine .block (build { hw with effect := .refl (rs := area sp) } code user some' wr)
    fun x ⟨q, hx, at_, x0⟩ => ?_
  -- The nested call of DoubleHashRaw.
  have own := own.after hx.effect.grown
  have hidden := at_.hidden hx.frame some'
  have hf := at_.frame hx.frame some'
  obtain ⟨b, low⟩ : ∃ b, b = sp - word 112 := ⟨_, rfl⟩
  have deep' := hf.held.deep
  dsimp only at deep'
  have num : b.toNat = sp.toNat - 112 := by rw [low]; exact StackArea.below_nat (by omega)
  have up : sp = b + 112 := by rw [low]; exact (BitVec.sub_add_cancel _ _).symm
  have entry : sp - 8 = b + 104 := by rw [up]; bv_decide
  have span : Span p.readable (sp + 40) 72 :=
    hf.held.high hf.held.read (off := 40) (n := 72) (by decide : 40 + 72 ≤ 200)
  have inner := hf.nest (k := 112) (d := depth - 240) (top := 152) 40 72 (by dsimp only; omega)
    (by decide) (by decide : 40 + 72 ≤ 200) rfl
  change GoFrame p H ⟨sp - word 112, depth - 240, 152⟩ _ (fun x => I x ∨ Near (sp + 40) 72 x) _ _
    at inner
  rw [← low] at inner
  have hx' := hx.step (rs := []) hidden (of_decide_eq_true rfl) (by decide)
  have access : Span p.readable (sp + 40) 72 ∧
      Span (fun x => I x ∨ Near (sp + 40) 72 x) (sp + 40) 72 :=
    ⟨span, (Near.span span).mono fun _ => .inr⟩
  have captured : v.Captured x.mem (sp + 40) := by
    have at_ (off k : Nat) (y : Word) (mem : (40 + off, k, y) ∈ closure v) :
        readLE x.mem (sp + 40 + word off) k = y := by
      rw [BitVec.add_assoc, show (40 : Word) + word off = word (40 + off) from
        (BitVec.ofNat_add 40 off).symm]
      exact hx'.holds _ (.tail _ (.tail _ mem))
    refine ⟨at_ 8 8 _ ?_, at_ 16 4 _ ?_, at_ 24 8 _ ?_, at_ 32 8 _ ?_, at_ 40 8 _ ?_, at_ 48 8 _ ?_,
      at_ 56 8 _ ?_, at_ 64 8 _ ?_⟩ <;> (unfold closure; field_mem)
  have serial := Segwit.serializes (depth := depth - 248)
    (by rw [show depth - 248 - 184 = depth - 432 by omega]; exact env.widen hf)
    (env.hashed hf hashed) (by omega) access captured
  rw [env.body hf] at serial
  have arg : Span p.readable (sp + 40) 8 ∧
      Span (fun x => I x ∨ Near (sp + 40) 72 x) (sp + 40) 8 :=
    ⟨by simpa using access.1.field 0 8 (by decide), by simpa using access.2.field 0 8 (by decide)⟩
  have target : readLE x.mem (sp + 40) 8 = Segwit.here :=
    hx'.holds (40, 8, Segwit.here) (.tail _ (.tail _ (.head _)))
  have small : (witnessV0Preimage (WitnessScriptCode.expand raw) (UInt64.ofBitVec v.amount)
      (TxRead.body start v.tx) i v.hashType).length < 2 ^ 61 := by
    have a := WitnessScriptCode.preimage_length (WitnessScriptCode.expand raw)
      (UInt64.ofBitVec v.amount) (TxRead.body start v.tx) i v.hashType
    have b := WitnessScriptCode.expand_length raw
    have c := env.size.2.2.2
    omega
  have link : readLE x.mem (b + word 104) 8 = here + 293 := by
    rw [show b + word 104 = sp - 8 from entry.symm, ← at_.1.stack]
    exact at_.link
  unfold hashing at room ⊢
  have left : H.charge 120 + fee + Segwit.total H fee + fee ≤ H.room x.mem := by
    have a := hw.effect.grown.room
    have b := hx.effect.grown.room
    change _ + (0 + H.charge 32) ≥ _ at a
    have c := hidden.grown.room
    omega
  refine .bind (HashDriver.run (f := Segwit.here) (sp := b) (depth := depth - 240)
    (d := depth - 248) (start := x.mem) (I := fun x => I x ∨ Near (sp + 40) 72 x)
    (fun t mem => (env.driver t mem).widen hf) user
    (fun t mem => (env.tables t mem).widenX86 hf) inner (by rw [← entry]; exact at_.1)
    (by rw [← entry, num]; bv_omega) (by rw [link]; decide) hx'.cached env.makes env.sha
    (by omega) (by omega) (by rw [x0]; exact arg) (by rw [x0]; exact target) (by decide)
    (by rw [x0]; exact serial) small left) fun y ⟨yr, _, result, effect⟩ => ?_
  rw [link, ← up] at yr
  rw [← up] at result
  have lifted : GoEffect p writerAssert H sp [(sp + word 0, 40)]
      (H.charge 120 + fee + Segwit.total H fee + fee) x.mem y.mem := by
    refine hf.lift (k := 112) (by dsimp only; omega) (by rw [← low]; exact effect) fun r mem => ?_
    simp only [HashDriver.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ⟨0, by rw [low]; exact (BitVec.add_zero _).symm, (by decide : 0 + 104 ≤ 112)⟩
    refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
    rw [← up, show sp + word 0 = sp from BitVec.add_zero _]
    exact .refl _
  have own := (own.after hidden.grown).after lifted.grown
  have hy := Kept.step { hx' with effect := hw.effect.trans hx'.effect } (rs := [(0, 40)]) lifted
    (of_decide_eq_true rfl) (by decide)
  have hy := hy.forget (l' := [(112, 8, o), (128, 8, readLE s.mem (s.regs 4) 8)]) fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rw [w0]; field_mem
    field_mem
  refine Served.block (leave hy code user yr canonical own old)
    fun k ⟨kr, k0, k3, k1, k7, k6, km, hk⟩ => .done ⟨?_, o, k0, k3, k1, k7, k6, ?_, old, ?_, ?_⟩
  · unfold Back
    rw [show s.regs 4 + 8 = sp + 136 by rw [stack, BitVec.add_assoc]; rfl]
    exact kr
  · have moved := own.own (C := writerAssert) (rs := [(o, 32)]) (List.mem_singleton_self _)
      (moved_bytes y.mem sp o).1
    have own := own.after moved.grown
    rw [km]
    exact .fresh frame own.read own.write old fun j hj => (own.safe.2 j hj).live
  · rw [km]
    exact (moved_bytes _ _ _).2.trans result
  have whole := hk.effect
  rw [base] at whole
  refine (frame.lift (k := 128) (by dsimp only; omega) whole fun r mem => ?_).weaken
    (by change 0 + H.charge 32 + 0 + _ ≤ _; omega)
  simp only [area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
  rw [← base, stack, BitVec.add_assoc]
  exact .refl _

end BtcLean.Impl.ISA.X86.SegwitHash
