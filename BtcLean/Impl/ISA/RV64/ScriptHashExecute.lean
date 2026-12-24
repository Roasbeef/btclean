import BtcLean.Impl.ISA.RV64.ExecuteSequence
import BtcLean.Impl.ISA.RV64.ScriptHashEnter
import BtcLean.Impl.ISA.RV64.ScriptHashFirst
import BtcLean.Impl.ISA.RV64.ScriptHashJudge
import BtcLean.Impl.ISA.RV64.ScriptHashKeyRun
import BtcLean.Impl.ISA.RV64.ScriptHashLock
import BtcLean.Impl.ISA.RV64.ScriptHashMiss
import BtcLean.Impl.ISA.RV64.ScriptHashOpened
import BtcLean.Impl.ISA.RV64.ScriptHashServices

/-!
  # Execute on a P2SH input with a one-key redeem script on RV64

  Checked claims:
  * From the entry of Execute, every run returns to the caller. The error is nil
    if and only if the redeem script has the right hash and the signature check
    of the rule answers true.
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
  {I : Word → Prop} {m : Memory} {old g vm pair main ra sdata scap data cap txs : Word}
  {unlocking digest : List UInt8} {prior : List Script.Token} {sig redeem key : Script.Token}
  {flags : Script.Flags} {ctx : SpendContext} {t : State} {depth e k fee e' fee' budget : Nat}

/-- What Execute takes from the heap for a stack of `n` items. -/
def spendCost (H : GoHeap) (n hash check : Nat) : Nat :=
  H.charge 24 + H.charge (24 * n) + (H.charge 20 + hash + H.charge 1) +
    (H.charge 24 + H.charge 96) + (check + H.charge 24 + H.charge 24)

/-- Execute on a P2SH input. -/
theorem executeRun (services : Services p lib H S V E e fee e' fee' k)
    (h : Opened p H I S V E m old g vm pair main sdata scap data cap txs depth e e' k unlocking
      digest flags ctx)
    (seq : Spend.PushSequence unlocking (prior ++ [sig, redeem]))
    (few : prior.length + 2 ≤ 999) (lock : Spend.KeyScript redeem.data key)
    (pushed : 1 ≤ key.opcode.toNat) (even : ra &&& ~~~1 = ra)
    (cost : ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) redeem.data sig.data heap +
          H.charge 1 ≤ budget)
    (room : spendCost H (prior.length + 2) fee budget ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      ((u.regs 10 == 0) = true ↔ Hash160.hash160 redeem.data = digest ∧
        Spend.checkSigAnswer flags ctx .base redeem.data sig.data key.data = .ok true) →
      (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post t := by
  have total : (prior ++ [sig, redeem]).length = prior.length + 2 := by simp
  have w := h.world
  have env := w.wide h.unlocking
  have boundRedeem := seq.bounds redeem (by simp)
  have boundSig := seq.bounds sig (by simp)
  have some_ : 0 < unlocking.length := by
    rcases Nat.eq_zero_or_pos unlocking.length with zero | pos
    · have nil := List.length_eq_zero_iff.mp zero
      have := congrArg List.length seq.readAll
      rw [nil, total] at this
      simp [Script.Token.readAll] at this
    · exact pos
  unfold spendCost at room
  -- The unlocking script.
  refine Served.block (firstRun w h.unlocking h.fields h.header h.version h.callback h.fresh
    h.counters pc link top thread ptr mem) ?_
  rintro u0 ⟨mem0, ready0⟩
  have valid : ScriptIndex 0 := by
    unfold ScriptIndex
    decide
  have wideScript := h.unlocking.rebase (J := fun x => I x ∨ H.records x) (heap := m)
    (fun _ _ => rfl) fun _ => .inl
  refine Served.block (ready0.sequence valid env wideScript h.short seq some_
    (by rw [total]; omega)) ?_
  rintro u1 ⟨after1, items1, kept1, saved1⟩
  obtain ⟨frame1, grown1, w1⟩ := w.stepped after1.kept h.unlocking
  rw [total] at after1
  have field0 (off n : Nat) (fits : off + n ≤ 440) :
      readLE u0.mem (vm + word off) n = readLE m (vm + word off) n := by
    rw [mem0]
    exact saved_framed m (base old) vm ra _ _ ((separate env.clear).1.field off n fits)
  -- The end of the unlocking script.
  have left1 := grown1.room
  refine endRun services.boxes w1 (h.tools.after frame1 fun _ => id)
    (h.unlocking.rebase frame1.same fun _ => id) h.short (by omega) h.apart after1.rebase
    (by omega) fun u2 ended => ?_
  obtain ⟨at2, stack2, thread2, w2, frame2, grown2, engine2, items2, slots2⟩ := ended
  obtain ⟨pc2, r2, m2⟩ := u2
  dsimp only at at2 stack2 thread2 w2 frame2 grown2 engine2 items2 slots2
  subst pc2
  have same2 (x : Word) (input : I x) : m2 x = m x :=
    (frame2.same x input).trans (frame1.same x input)
  have field2 (off n : Nat) (fits : off + n ≤ 440)
      (a : off + n ≤ 160 ∨ 168 ≤ off ∧ off + n ≤ 176 ∨ 264 ≤ off)
      (b : off + n ≤ 296 ∨ 304 ≤ off) (c : off + n ≤ 376 ∨ 384 ≤ off) :
      readLE m2 (vm + word off) n = readLE m (vm + word off) n :=
    (engine2 off n fits (by omega)).trans ((kept1 off n fits a b c).trans (field0 off n fits))
  have row2 (j o : Nat) (hj : j < 1003) (fits : o + 8 ≤ 24) :
      readLE m2 (StackPush.slot main j + word o) 8 =
        readLE u1.mem (StackPush.slot main j + word o) 8 := by
    have h := items2 (24 * j + o) 8 (by omega)
    rwa [show main + word (24 * j + o) = StackPush.slot main j + word o by
      rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  have header2 : SliceAt m2 (vm + 288) main (word (prior.length + 2)) 1003 := by
    have h0 := engine2 288 8 (by decide) (by decide)
    have h1 := engine2 296 8 (by decide) (by decide)
    have h2 := engine2 304 8 (by decide) (by decide)
    have h := after1.header
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩
  have fields2 : PushFields m2 vm 0 := by
    obtain ⟨f152, f136, f424, f360, f312, f328⟩ := after1.fields
    exact ⟨(engine2 152 8 (by decide) (by decide)).trans f152,
      (engine2 136 8 (by decide) (by decide)).trans f136,
      (engine2 424 8 (by decide) (by decide)).trans f424,
      (engine2 360 8 (by decide) (by decide)).trans f360,
      (engine2 312 1 (by decide) (by decide)).trans f312,
      (engine2 328 8 (by decide) (by decide)).trans f328⟩
  have calls2 : SavedCalls m2 (base old) vm ra := by
    obtain ⟨c0, c256, c264, c280, c288⟩ := after1.calls
    exact ⟨(slots2 0 (by decide)).trans c0, (slots2 256 (by decide)).trans c256,
      (slots2 264 (by decide)).trans c264, (slots2 280 (by decide)).trans c280,
      (slots2 288 (by decide)).trans c288⟩
  have tools2 : Tools p I m2 := (h.tools.after frame1 fun _ => id).after frame2 fun _ => id
  have locking2 := h.locking.rebase (J := I) same2 fun _ => id
  have locked : ([0xa9, 0x14] ++ digest ++ [0x87]).length = 23 := by simp [h.hash]
  have entry2 : SliceAt m2 (pair + 24) data (word ([0xa9, 0x14] ++ digest ++ [0x87]).length)
      cap := by
    have e := h.entry
    have read (off : Nat) (fits : off + 8 ≤ 48) : readLE m2 (pair + word off) 8 =
        readLE m (pair + word off) 8 := (frame2.read (h.list.1.field off 8 fits)).trans
          (frame1.read (h.list.1.field off 8 fits))
    have r0 := read 24 (by decide)
    have r1 := read 32 (by decide)
    have r2 := read 40 (by decide)
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at e ⊢
    exact ⟨r0.trans e.1, r1.trans e.2.1, r2.trans e.2.2⟩
  have left2 := grown2.room
  -- The switch to the locking script.
  refine lockRun services.tables w2 tools2 locking2 (by simp) (by omega) h.aligned h.apart h.list
    entry2 ((field2 128 8 (by decide) (by decide) (by decide) (by decide)).trans h.listed.1) fields2
    ((field2 82 1 (by decide) (by decide) (by decide) (by decide)).trans h.marked)
    ((field2 80 2 (by decide) (by decide) (by decide) (by decide)).trans h.version) header2
    (by omega) ((slots2 248 (by decide)).trans saved1) calls2 stack2 thread2 (by omega)
    fun u3 q m3 at3 => ?_
  have wide3 : ∀ x, I x → I x ∨ Inner q (24 * (prior.length + 2)) x := fun _ => .inl
  have same3 (x : Word) (input : I x) : m3 x = m x := (at3.frame.same x input).trans (same2 x input)
  -- The two top items of the unlocking script.
  have lengths : (prior ++ [sig, redeem]).length = prior.length + 1 + 1 := total
  have getSig : (prior ++ [sig, redeem])[prior.length]'(by omega) = sig := by simp
  have getRedeem : (prior ++ [sig, redeem])[prior.length + 1]'(by omega) = redeem := by simp
  obtain ⟨sigPtr, sigCap, sigSlot, sigI, sigR, sigView, ⟨sigFit, sigLimit⟩, -⟩ :=
    itemAt seq h.unlocking items1 _ getSig
  obtain ⟨rPtr, rCap, rSlot, rI, rR, rView, ⟨rFit, rLimit⟩, inside⟩ :=
    itemAt seq h.unlocking items1 _ getRedeem
  obtain ⟨off, rfl, offFits⟩ := inside boundRedeem.1
  have capNat : (word rCap).toNat = rCap := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have redeemInput : ParseInput p I m old g (sdata + word off) (word rCap) redeem.data :=
    h.unlocking.part h.table offFits boundRedeem.1 rView (by omega) (by omega) lock.1
  have slot2 {j : Nat} {x y z : Word} (hj : j < 1003)
      (s : SliceAt u1.mem (StackPush.slot main j) x y z) :
      SliceAt m2 (StackPush.slot main j) x y z :=
    ⟨(row2 j 0 hj (by decide)).trans s.1, (row2 j 8 hj (by decide)).trans s.2.1,
      (row2 j 16 hj (by decide)).trans s.2.2⟩
  have copied3 {j : Nat} {x y z : Word} (hj : j < prior.length + 2)
      (s : SliceAt m2 (StackPush.slot main j) x y z) : SliceAt m3 (q + word (24 * j)) x y z := by
    have s0 := at3.copied j hj 0 (by simp)
    have s8 := at3.copied j hj 8 (by simp)
    have s16 := at3.copied j hj 16 (by simp)
    exact ⟨s0.trans s.1, s8.trans s.2.1, s16.trans s.2.2⟩
  have left3 := at3.grown.room
  have locking3 := h.locking.rebase (J := fun x => I x ∨ Inner q (24 * (prior.length + 2)) x)
    same3 wide3
  have frame3 := (frame1.trans frame2).trans at3.frame
  have code3 := h.handlers.after frame3 wide3
  -- The locking script.
  refine judgeRun (item := redeem.data) (value := sdata + word off) (vcap := word rCap)
    services.make services.hash services.makes at3.world h.deep code3 h.aligned h.apart h.hash
    locking3 at3.ready (by omega)
    (kept_slice at3.slots (by omega) (slot2 (by omega) rSlot))
    ⟨rI.mono wide3, rR⟩ (fun i hi => (same3 _ (rI.2 i hi)).trans (rView i hi))
    ⟨by omega, by omega⟩ (by omega) fun u4 ptr bit verdict done own slot => ?_
  have same4 (x : Word) (input : I x) : u4.mem x = m x :=
    (done.frame.same x (.inl input)).trans (same3 x input)
  have field4 (off n : Nat) (fits : off + n ≤ 440) (a : off + n ≤ 152 ∨ 304 ≤ off)
      (c : off + n ≤ 376 ∨ 384 ≤ off) :
      readLE u4.mem (vm + word off) n = readLE m (vm + word off) n :=
    (done.engine off n fits (by omega) (by omega) c).trans
      ((at3.fields off n fits (by omega) c).trans (field2 off n fits (by omega) (by omega) c))
  have after4 := done.after
  rw [← locked] at after4
  have locking4 := locking3.rebase (J := fun x => I x ∨ Inner q (24 * (prior.length + 2)) x)
    done.frame.same fun _ => id
  have tools4 := (tools2.after at3.frame wide3).after done.frame fun _ => id
  have left4 := done.grown.room
  cases bit with
  | false =>
    have wrong : ¬Hash160.hash160 redeem.data = digest := by simpa using verdict
    exact missRun services.boxes done.world tools4 locking4 (by omega) (by omega) h.aligned h.apart
      after4 ((field4 82 1 (by decide) (by decide) (by decide)).trans h.marked) even slot
      (by omega) fun u pc sp g' no kept => next u pc sp g'
        (by simpa [wrong] using no) fun x input => (kept x (.inl input)).trans (same4 x input)
  | true =>
  have right : Hash160.hash160 redeem.data = digest := by simpa using verdict.symm
  obtain ⟨own, one, miss⟩ := own rfl
  have listed : Span (fun x => I x ∨ Inner q (24 * (prior.length + 2)) x) q
      (24 * (prior.length + 2)) :=
    ⟨at3.read.1.1, fun i hi => .inr (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)⟩
  have copied4 {j : Nat} {x y z : Word} (hj : j < prior.length + 2)
      (s : SliceAt m3 (q + word (24 * j)) x y z) : SliceAt u4.mem (q + word (24 * j)) x y z := by
    have row := listed.field (24 * j) 24 (by omega)
    exact ⟨(done.frame.read (row.field 0 8 (by decide))).trans s.1,
      (done.frame.read (row.field 8 8 (by decide))).trans s.2.1,
      (done.frame.read (row.field 16 8 (by decide))).trans s.2.2⟩
  have saved4 (off : Nat) (a : 264 ≤ off) (b : off + 8 ≤ 288) :
      readLE u4.mem (vm + word off) 8 = readLE u3.mem (vm + word off) 8 :=
    done.engine off 8 (by omega) (by omega) (by omega) (by omega)
  have redeem4 := redeemInput.rebase
    (J := fun x => I x ∨ Inner q (24 * (prior.length + 2)) x) same4 wide3
  have small := lock.length_le
  -- The switch to the redeem script.
  refine enterRun (n := prior.length + 1) (d := prior.length + 1) (q := q) services.grow
    services.boxes done.world tools4 locking4 (by omega) after4 h.aligned h.apart (by omega)
    (by omega) done.saved ((field4 82 1 (by decide) (by decide) (by decide)).trans h.marked)
    ((field4 80 2 (by decide) (by decide) (by decide)).trans h.version)
    ⟨(field4 128 8 (by decide) (by decide) (by decide)).trans h.listed.1,
      (field4 144 8 (by decide) (by decide) (by decide)).trans h.listed.2⟩
    ⟨h.list.1.mono wide3, h.list.2.1⟩ slot own one miss
    ⟨(saved4 264 (by decide) (by decide)).trans at3.saved.1,
      (saved4 272 (by decide) (by decide)).trans at3.saved.2.1,
      (saved4 280 (by decide) (by decide)).trans at3.saved.2.2⟩ (by omega)
    ⟨listed, at3.read.1, at3.read.2⟩
    (copied4 (by omega) (copied3 (by omega) (slot2 (by omega) rSlot))) redeem4 (by omega)
    (fun nil => by simp [nil] at boundRedeem) ?_ (by omega) fun u5 arr m5 at5 => ?_
  · exact {
      slot := h.opcodes.slot.mono wide3
      records := h.opcodes.records.mono wide3
      hits := h.opcodes.hits.mono wide3
      live := (h.opcodes.after same4).live
      lookup := fun i hi => redeem4.access.lookup i hi }
  have left5 := at5.grown.room
  -- The redeem script.
  refine keyRun services.boxes services.covers services.calls h.room h.aligned h.apart at5 tools4
    redeem4 lock pushed (by omega) ((h.images.later frame3 wide3).later done.frame fun _ => id)
    h.depths (h.inputs.later same4 wide3 fun off n fits => field4 off n (by omega) (by omega)
      (by omega)) (by rw [field4 0 4 (by decide) (by decide) (by decide)]; exact h.clean)
    (copied4 (by omega) (copied3 (by omega) (slot2 (by omega) sigSlot)))
    ⟨sigI.mono wide3, sigR, fun i hi => (same4 _ (sigI.2 i hi)).trans (sigView i hi)⟩
    ⟨boundSig.2, sigFit, sigLimit⟩ (fun heap slices body => cost _ _ _ heap slices body)
    (by omega) even fun u pc sp g' iff_ kept => next u pc sp g' (iff_.trans (by simp [right]))
      fun x input => (kept x (.inl input)).trans (same4 x input)

end BtcLean.Impl.ISA.RV64.ScriptHash
