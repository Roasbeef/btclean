import BtcLean.Impl.ISA.RV64.ScriptHashJudge
import BtcLean.Impl.ISA.RV64.ScriptHashSpendRun
import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # The one-key redeem script on RV64

  Checked claims:
  * From the first opcode of `<key> OP_CHECKSIG` as redeem script, every run
    returns to the caller of Execute. The error is nil if and only if the
    signature check of the rule answers true.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m heap : Memory} {old g vm arr main ra data cap q txs sigPtr : Word}
  {bytes sig : List UInt8} {key : Script.Token} {flags : Script.Flags} {ctx : SpendContext}
  {t : State} {depth d e fee budget sigCap : Nat}

/-- The redeem script with the signature as the top of the saved stack. -/
theorem keyRun (boxes : Boxes p lib H) (covers : Digest.Covers p H S e fee)
    (calls : OpCheckSig.Calls p lib H S V E e fee) (deep : 1232 + e ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (at_ : Entered p H I m heap old g vm arr main ra data cap q bytes depth (d + 1) t)
    (tools : Tools p I m) (redeem : ParseInput p I m old g data cap bytes)
    (lock : Spend.KeyScript bytes key) (pushed : 1 ≤ key.opcode.toNat) (bound : d + 2 ≤ 1000)
    (images : OpCheckSig.Images p I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p I old vm txs flags ctx m m)
    (clean : readLE m (vm + word 0) 4 &&& 32 = 0)
    (sigItem : SliceAt m (q + word (24 * d)) sigPtr (word sig.length) (word sigCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ sig.length ≤ sigCap ∧ sigCap < 2 ^ 63)
    (cost : ∀ heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) bytes sig heap + H.charge 1 ≤ budget)
    (room : budget + H.charge 24 + H.charge 24 ≤ H.room heap) (even : ra &&& ~~~1 = ra)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔
        Spend.checkSigAnswer flags ctx .base bytes sig key.data = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  have len := lock.length_le
  obtain ⟨tail, eq, parsed⟩ := lock.read
  have whole := redeem.valid
  have key_ := lock.2.2
  have consumed := (Script.Token.read_consumes parsed)
  have total : key.byteSize + 1 = bytes.length := by
    have := consumed.2.2.2
    rw [eq]
    simpa using this
  have rest_ : bytes.drop key.byteSize = [172] := by
    rw [eq]
    exact consumed.2.2.1.symm
  have last : ∀ h : key.byteSize < bytes.length, bytes[key.byteSize] = 172 := by
    intro h
    have := List.getElem_drop (xs := bytes) (i := key.byteSize) (j := 0) (h := by simpa using h)
    simp only [Nat.add_zero] at this
    rw [← this]
    simp [rest_]
  have w := at_.world
  have wide : ∀ x, I x → I x ∨ Inner arr 96 x := fun _ => .inl
  have script := redeem.rebase (J := fun x => I x ∨ Inner arr 96 x) at_.frame.same wide
  have valid : ScriptIndex 2 := by
    unfold ScriptIndex
    decide
  have first : ∀ h : 0 < bytes.length, bytes[0] = key.opcode := by
    intro h
    simp [eq]
  have parsed0 : Script.Token.read (bytes[0]'(by omega)) (bytes.drop (0 + 1)) =
      some (key, [172]) := by
    rw [first]
    rw [show bytes.drop (0 + 1) = tail by rw [eq]; rfl]
    exact parsed
  refine Served.block (pushAdvance w script at_.ready valid (by omega) (by omega) (by omega)
    whole parsed0 pushed key_.1 key_.2) ?_
  rintro t1 ⟨adv, item⟩
  obtain ⟨keyPtr, keyCap, keyItem, keyI, keyR, keyView, ⟨keyFit, keyLimit⟩, -⟩ :=
    payload item script (by omega) parsed0
  have script1 := script.rebase (J := fun x => I x ∨ Inner arr 96 x) adv.frame.same fun _ => id
  rw [Nat.zero_add] at adv
  refine Served.block (adv.world.next adv.after script1 (by omega) (by omega) (by omega)) ?_
  rintro t2 ⟨mem2, ready⟩
  -- Fields of the engine since the end of the locking script.
  have store (off k : Nat) (fits : off + k ≤ 440) (gap : off + k ≤ 160 ∨ 168 ≤ off) :
      readLE t2.mem (vm + word off) k = readLE t1.mem (vm + word off) k := by
    rw [mem2]
    exact (field_apart (at_ := 160) (size := 8) fits gap (by decide)).read_store _ _
  have near (off k : Nat) (fits : off + k ≤ 440)
      (a : off + k ≤ 160 ∨ 168 ≤ off ∧ off + k ≤ 176 ∨ 264 ≤ off)
      (b : off + k ≤ 296 ∨ 304 ≤ off) (c : off + k ≤ 376 ∨ 384 ≤ off)
      (d : off + k ≤ 160 ∨ 168 ≤ off) :
      readLE t2.mem (vm + word off) k = readLE t.mem (vm + word off) k :=
    (store off k fits d).trans (adv.engine off k fits a b c)
  have field (off k : Nat) (fits : off + k ≤ 104 ∨ 392 ≤ off ∧ off + k ≤ 440) :
      readLE t2.mem (vm + word off) k = readLE m (vm + word off) k :=
    (near off k (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (at_.fields off k (by omega) (by omega) (by omega) (by omega))
  have same (x : Word) (mem : I x) : t1.mem x = m x :=
    (adv.frame.same x (.inl mem)).trans (at_.frame.same x mem)
  have inputs2 := inputs.later same wide field
  have images1 := (images.later at_.frame wide).later adv.frame fun _ => id
  have listed : Span (fun x => I x ∨ Inner arr 96 x) arr 96 :=
    ⟨at_.list.1.1, fun i hi => .inr (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)⟩
  have record : SliceAt t1.mem (arr + 48) data (word bytes.length) cap := by
    have h := at_.list.2.2
    have r (off : Nat) (fits : off + 8 ≤ 96) := adv.frame.read (listed.field off 8 fits)
    have r0 := r 48 (by decide)
    have r1 := r 56 (by decide)
    have r2 := r 64 (by decide)
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact ⟨r0.trans h.1, r1.trans h.2.1, r2.trans h.2.2⟩
  have slots2 : PriorSlots main (d + 2) t1.mem t2.mem := by
    rw [mem2]
    exact index_slots apart (by omega) _ _
  have sig1 : SliceAt t1.mem (StackPush.slot main d) sigPtr (word sig.length) (word sigCap) := by
    refine kept_slice adv.slots (Nat.lt_succ_self d) ?_
    have s0 := at_.items d (Nat.lt_succ_self d) 0 (by simp)
    have s8 := at_.items d (Nat.lt_succ_self d) 8 (by simp)
    have s16 := at_.items d (Nat.lt_succ_self d) 16 (by simp)
    exact ⟨s0.trans sigItem.1, s8.trans sigItem.2.1, s16.trans sigItem.2.2⟩
  have left := adv.grown.room
  refine signatureStep (slices := ⟨keyPtr, keyCap, sigPtr, sigCap⟩) (flags := flags) (ctx := ctx)
    (sig := sig) (key := key.data) (budget := budget) covers calls adv.world deep aligned apart
    script1 ready bound (by decide) (by omega) (by omega) (last _) images1 depths inputs2
    ⟨(near 128 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans at_.scripts.1,
      (near 136 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        at_.scripts.2.1, ready.fields.1,
      (near 168 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        at_.scripts.2.2⟩
    ⟨listed, at_.list.1, at_.list.2.1, record⟩ (kept_slice slots2 (by omega) keyItem)
    (kept_slice slots2 (by omega) sig1)
    ⟨keyI, keyR, fun i hi => (adv.frame.same _ (keyI.2 i hi)).trans (keyView i hi)⟩
    ⟨sigRead.1.mono wide, sigRead.2.1, fun i hi =>
      (same _ (sigRead.1.2 i hi)).trans (sigRead.2.2 i hi)⟩
    ⟨sizes.1, key_.2⟩ ⟨sizes.2, keyFit, keyLimit⟩ (fun h body => cost h _ body) (by omega) even
    (fun u ptr bit answer done own top => ?_) fun u failure err answer _ pc sp g' no kept => ?_
  · have script3 := script1.rebase (J := fun x => I x ∨ Inner arr 96 x) done.frame.same
      fun _ => id
    have after := done.after
    rw [total] at after
    have left3 := done.grown.room
    have tools1 := ((tools.after at_.frame wide).after adv.frame fun _ => id).after done.frame
      fun _ => id
    have far (off k : Nat) (fits : off + k ≤ 104 ∨ 392 ≤ off ∧ off + k ≤ 440) :
        readLE u.mem (vm + word off) k = readLE m (vm + word off) k :=
      (done.engine off k (by omega) (by omega) (by omega) (by omega)).trans (field off k fits)
    refine closeRun boxes done.world tools1 script3 (by omega) (by omega) apart after
      (((done.engine 136 8 (by decide) (by decide) (by decide) (by decide)).trans
        (near 136 8 (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        at_.scripts.2.1) even ((far 392 8 (by decide)).trans inputs.legacy.1)
      (by rw [far 0 4 (by decide)]; exact clean) own top (by omega)
      fun v pc sp g' eq' kept => next v pc sp g' ?_ fun x mem => ?_
    · rw [eq', answer]
      cases bit <;> simp
    · exact (kept x (.inl mem)).trans ((done.frame.same x (.inl mem)).trans (same x mem))
  · refine next u pc sp g' ?_ fun x mem => (kept x (.inl mem)).trans (same x mem)
    rw [answer]
    simpa using no

end BtcLean.Impl.ISA.RV64.ScriptHash
