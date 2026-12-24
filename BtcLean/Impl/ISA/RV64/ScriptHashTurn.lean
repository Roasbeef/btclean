import BtcLean.Impl.ISA.RV64.ScriptHashRedeemRun

/-!
  # Step goes from the locking script to the redeem script on RV64

  This joins the check of the locking script with the restored stack, so it
  covers all of Step's work between the two scripts of a P2SH spend.

  Checked claims:
  * If the locking script leaves true and the redeem script parses, every run
    reaches the tokenizer setup with the redeem script's header.
  * The stack then holds the saved headers except the last one.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main pair q data cap g buf icap : Word}
  {n d : Nat} {item bytes : List UInt8}

/-- A P2SH spend with a true locking script and a redeem script that parses
gets to the redeem script. -/
theorem turnRun (grow : GrowsList p lib H) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 328 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (token : Linked p I m (btcdRV64NextBase, btcdRV64Next))
    (jump : Linked p I m (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I m (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (set : Linked p I m (btcdRV64SetStackBase, btcdRV64SetStack))
    (drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN))
    (desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m)
    (tables : Tables p I data bytes m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + 264) 8 = vm)
    (index : readLE m (vm + 152) 8 = 1) (marked : readLE m (vm + 82) 1 = 1)
    (version : readLE m (vm + 80) 2 = 0) (untapped : readLE m (vm + 424) 8 = 0)
    (list : readLE m (vm + 128) 8 = pair ∧ readLE m (vm + 136) 8 = 2 ∧ readLE m (vm + 144) 8 = 2)
    (array : Span I pair 48 ∧ Span p.readable pair 48) (some_ : 0 < d) (bound : d + 1 ≤ 1000)
    (stack : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (last : SliceAt m (StackPush.slot main d) buf (word item.length) icap)
    (result : Span I buf item.length ∧ Span p.readable buf item.length)
    (view : ∀ j (hj : j < item.length), m (buf + word j) = item[j].toBitVec)
    (yes : Script.castToBool item = true) (limit : item.length < 2 ^ 63)
    (slice : readLE m (vm + 264) 8 = q ∧ readLE m (vm + 272) 8 = word (n + 1) ∧
      readLE m (vm + 280) 8 = word (n + 1)) (few : n ≤ 1000)
    (source : Span I q (24 * (n + 1)) ∧ Span p.readable q (24 * (n + 1)) ∧ q.toNat % 8 = 0)
    (header : SliceAt m (q + word (24 * n)) data (word bytes.length) cap)
    (script : Span I data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (size : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap.toNat) (small : cap.toNat < 2 ^ 63)
    (nonempty : bytes ≠ []) (valid : Spend.Parses bytes) (room : H.charge 96 ≤ H.room m)
    (next : ∀ t v arr, Parsed p H a g I vm data (word bytes.length) cap d m v →
      Loading a g data (word bytes.length) cap t →
      Restored p H a g I vm main q arr data (word bytes.length) cap n v.mem t.mem →
      Served p lib post t) :
    Served p lib post ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  refine Served.block (redeemRun f own align items mainAligned apart deep slots step check pop nip
    parser token tables barrier top thread saved ⟨index, list.2.1⟩ marked version untapped bound
    stack last result view yes limit ⟨slice.1, slice.2.1⟩ few source header script contents size
    fits small valid) fun v done => ?_
  have f1 := done.frame
  have now {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p I v.mem t :=
    ⟨l.1, l.2.1, l.now f1⟩
  have field (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
      (x2 : off + k ≤ 296 ∨ 304 ≤ off) (x3 : off + k ≤ 376 ∨ 384 ≤ off) :=
    done.other off k fits x1 x2 x3
  have at_ := done.pc
  obtain ⟨pc, r1, m1⟩ := v
  dsimp only at at_
  subst pc
  obtain ⟨k0, k1, k2⟩ := stack
  simp only [BitVec.add_assoc] at k0 k1 k2
  have stack1 : SliceAt m1 (vm + 288) main (word d) 1003 := by
    simp only [SliceAt, BitVec.add_assoc]
    exact ⟨(field 288 8 (by decide) (by decide) (by decide) (by decide)).trans k0, done.size,
      (field 304 8 (by decide) (by decide) (by decide) (by decide)).trans k2⟩
  exact restoreRun grow f1.rebase (own.after done.grown) align (items.after done.grown) mainAligned
    apart (by omega) slots (now step) (now jump) (now body) (now set) (now drop) (now nip)
    ⟨desc.1, desc.2.1, f1.mapped desc.2.1 desc.2.2⟩
    ⟨barrier.1, barrier.2.1, (f1.read barrier.1).trans barrier.2.2⟩ done.stack done.thread done.nil
    ((done.slots 264 (by decide) (by decide)).trans saved) done.redeem done.index
    ((field 80 2 (by decide) (by decide) (by decide) (by decide)).trans version)
    ⟨(field 128 8 (by decide) (by decide) (by decide) (by decide)).trans list.1,
      (field 136 8 (by decide) (by decide) (by decide) (by decide)).trans list.2.1,
      (field 144 8 (by decide) (by decide) (by decide) (by decide)).trans list.2.2⟩ array stack1
    some_ (by omega)
    ⟨(field 264 8 (by decide) (by decide) (by decide) (by decide)).trans slice.1,
      (field 272 8 (by decide) (by decide) (by decide) (by decide)).trans slice.2.1,
      (field 280 8 (by decide) (by decide) (by decide) (by decide)).trans slice.2.2⟩ few
    ⟨SavedStack.front source.1 (by omega), SavedStack.front source.2.1 (by omega), source.2.2⟩
    (fun zero => nonempty (List.length_eq_zero_iff.mp (by
      have h := congrArg BitVec.toNat zero
      rw [word, BitVec.toNat_ofNat] at h
      change bytes.length % 2 ^ 64 = 0 at h
      omega)))
    (room.trans (by simpa using done.grown.room)) fun t arr load restored =>
      next t _ arr done load restored

end BtcLean.Impl.ISA.RV64.ScriptHash
