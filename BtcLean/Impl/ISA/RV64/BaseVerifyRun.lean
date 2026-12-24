import BtcLean.Impl.ISA.RV64.ExecuteProofInvoke
import BtcLean.Impl.ISA.RV64.ExecuteProofLeave
import BtcLean.Impl.ISA.RV64.ExecuteProofReturn
import BtcLean.Impl.ISA.RV64.ExecuteProofRoute
import BtcLean.Impl.ISA.RV64.BaseVerifyRecord

/-!
  # The whole RV64 call of the base verifier

  This joins the Verify method of btcd's base verifier with its callees. The
  script code is arbitrary, and so are the transaction, the input, the hash
  type and all addresses. The signature cache is off, and the instructions of
  the secp256k1 package are an assumption.

  Checked claims:
  * Every run from the entry returns the ECDSA verdict over the legacy
    signature hash of the script code without the signature pushes.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key msg : List UInt8} {method : UInt8} {m heap base : Memory} {msgAt : Word}
  {spent k size width : Nat} {s t : State}

/-- The low byte of a returned verdict. -/
def verdict (key der msg : List UInt8) : Word :=
  if Secp256k1.Ecdsa.verifyEncoded false key der msg then 1 else 0

/-- The state after the return. -/
structure Answer (H : GoHeap) (S V : Service) (c : Call) (bit : Word) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 160
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register is the verdict. -/
  bit : t.regs 10 &&& 0xff = bit
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : (c.area S V).Step H spent m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (c.sp + word (160 + i)) = m (c.sp + word (160 + i))

/-- The addresses of the ECDSA call. -/
def Call.ecdsa (c : Call) : Ecdsa.Call :=
  ⟨c.sp - word 104, c.thread, btcdRV64VerifySigCheckBase + 106⟩

/-- The area of the ECDSA call lies inside the area of the call. -/
theorem Call.ecdsa_fits (c : Call) (S V : Service) :
    104 + V.depth ≤ (c.area S V).depth ∧ 80 ≤ 104 + (c.area S V).top := by
  constructor
  · change 104 + V.depth ≤ 240 + S.depth + V.depth
    omega
  change 80 ≤ 104 + 176
  decide

/-- The state after the ECDSA call. -/
structure Checked (H : GoHeap) (S V : Service) (c : Call) (bit : Word) (spent : Nat)
    (m : Memory) (t : State) : Prop extends Held H S V c spent m t.mem where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64VerifySigCheckBase + 106
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp - word 104
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The verdict. -/
  bit : t.regs 10 &&& 0xff = bit
  /-- The saved links of the two frames in between. -/
  links : readLE t.mem (c.sp - word 104) 8 = btcdRV64CheckSignatureBase + 54 ∧
    readLE t.mem (c.sp - word 24) 8 = btcdRV64BaseSigVerifierVerifyBase + 210

/-- A saved link below the frame. -/
private theorem below_step (frame : Frame p H S V c size width) (deep : k ≤ 240) (up : 8 ≤ k)
    (v : Word) : (c.area S V).Step H 0 m (storeLE 8 m (c.sp - word k + 0#64) v) ∧
      ∀ x : Word, 8 ≤ (x - (c.sp - word k)).toNat →
        storeLE 8 m (c.sp - word k + 0#64) v x = m x := by
  have writes : Changes [(c.sp - word k, 8)] m (storeLE 8 m (c.sp - word k + 0#64) v) :=
    .store (off := 0) (.head _) (by decide) rfl m v
  have each (x : Word) (off : 8 ≤ (x - (c.sp - word k)).toNat) :=
    writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact off
  refine ⟨.stack frame.held fun x off => each x (frame.held.off_low off ?_ (by omega)), each⟩
  change k ≤ 240 + S.depth + V.depth
  omega

/-- The three slices of the record. -/
private theorem Record.after {keyAt keyLen keyCap derAt derLen derCap msgAt msgLen msgCap : Word}
    {sp : Word}
    (h : Record sp keyAt keyLen keyCap derAt derLen derCap msgAt msgLen msgCap m)
    (same : ∀ off n, off + n ≤ 104 → readLE heap (sp + 56 + BitVec.ofNat 64 off) n =
      readLE m (sp + 56 + BitVec.ofNat 64 off) n) :
    Record sp keyAt keyLen keyCap derAt derLen derCap msgAt msgLen msgCap heap := by
  have at_ (off n : Nat) (fits : off + n ≤ 104) :
      readLE heap (sp + (56 + BitVec.ofNat 64 off)) n =
        readLE m (sp + (56 + BitVec.ofNat 64 off)) n := by
    rw [← BitVec.add_assoc]
    exact same off n fits
  exact ⟨(at_ 0 1 (by decide)).trans h.tag,
    ⟨(at_ 8 8 (by decide)).trans h.key.1, (at_ 16 8 (by decide)).trans h.key.2.1,
      (at_ 24 8 (by decide)).trans h.key.2.2⟩,
    ⟨(at_ 32 8 (by decide)).trans h.der.1, (at_ 40 8 (by decide)).trans h.der.2.1,
      (at_ 48 8 (by decide)).trans h.der.2.2⟩,
    (at_ 80 8 (by decide)).trans h.msg.1, (at_ 88 8 (by decide)).trans h.msg.2.1,
    (at_ 96 8 (by decide)).trans h.msg.2.2⟩

/-- The words above a saved link keep their values. -/
private theorem below_read {b : Word} {k n : Nat} {v : Word}
    (apart : DisjointRead (c.sp - word k) 8 b n) :
    readLE (storeLE 8 m (c.sp - word k + 0#64) v) b n = readLE m b n := by
  rw [BitVec.add_zero]
  exact apart.read_store _ _

/-- From CheckSignature to the entry of the ECDSA call. -/
theorem Submitted.invoke (at_ : Submitted p H S V c key sig.dropLast msg msgAt spent m t)
    (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size sig.length) (room : spent + V.fee ≤ H.room m) :
    CheckedArrives p t (fun u => Ecdsa.Entry p H V c.ecdsa key sig.dropLast msg u ∧
      Held H S V c spent m u.mem ∧
      readLE u.mem (c.sp - word 104) 8 = btcdRV64CheckSignatureBase + 54 ∧
      readLE u.mem (c.sp - word 24) 8 = btcdRV64BaseSigVerifierVerifyBase + 210) := by
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have high := (held.base held.write).1
  have lined := frame.aligned
  have bound := env.bound
  have deep {k : Nat} (small : k ≤ 240) : k ≤ (c.area S V).depth := by
    change k ≤ 240 + S.depth + V.depth
    omega
  have below {k : Nat} (small : k ≤ 240) : (c.sp - word k).toNat = c.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have write {k : Nat} (small : k ≤ 240) (up : 8 ≤ k) (even : k % 8 = 0) :
      DataAccess p.writable (c.sp - word k + 0#64) 8 := by
    rw [BitVec.add_zero]
    exact ⟨by rw [below small]; omega, held.low held.write (deep small) (by omega)⟩
  have text {i : Word × Array (BitVec 8)} (mem : i ∈ texts) {k : Nat} (small : k ≤ 240)
      (up : 8 ≤ k) : DisjointRead (c.sp - word k + 0#64) 8 i.1 i.2.size := by
    rw [BitVec.add_zero]
    exact held.apart_low (frame.text mem) (deep small) (by omega)
  have here := env.after frame at_.step
  have guard : DataAccess p.readable (c.thread + 16) 8 :=
    ⟨lined.2.2.2, here.guard.mono fun _ h => h.read⟩
  obtain ⟨u, one, upc, ulink, usp, ug, u10, umem⟩ := proofRoute (sp := c.sp - word 24)
    (r := t.regs) (here.loaded _ (.tail _ (.head _))).2 (frame.code _ (.tail _ (.head _)))
    (by rw [at_.thread]; exact guard)
    (by
      have := here.bound
      rw [at_.thread, at_.stack]
      omega)
    (at_.stack.trans (BitVec.sub_add_cancel _ _).symm) (write (by decide) (by decide) (by decide))
    (text (.tail _ (.head _)) (by decide) (by decide)) at_.cache
  rw [← at_.pc] at one
  have away {k : Nat} (small : k ≤ 240) (up : 8 ≤ k) (i : Nat) (hi : i < 176) :
      8 ≤ (c.sp + word i - (c.sp - word k)).toNat := by
    rw [BitVec.toNat_sub, below small, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change c.sp.toNat + 176 ≤ _ at high
    omega
  have apart {k : Nat} (small : k ≤ 240) (up : 8 ≤ k) (off n : Nat) (fits : off + n ≤ 104) :
      DisjointRead (c.sp - word k) 8 (c.sp + 56 + BitVec.ofNat 64 off) n := fun i hi => by
    have far := away small up (56 + off + i) (by omega)
    rwa [word, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at far
  obtain ⟨step, spare⟩ := below_step (S := S) (V := V) (m := t.mem) (k := 24) frame (by decide)
    (by decide) (t.regs 1)
  have keep (off n : Nat) (fits : off + n ≤ 104) :=
    below_read (m := t.mem) (v := t.regs 1) (apart (k := 24) (by decide) (by decide) off n fits)
  have saved : readLE (storeLE 8 t.mem (c.sp - word 24 + 0#64) (t.regs 1)) (c.sp - word 24) 8 =
      t.regs 1 := by
    rw [BitVec.add_zero]
    exact Scan.read_eight _ _ _
  rw [← umem] at step spare keep saved
  have next := at_.toHeld.after step fun i hi _ => spare _ (away (by decide) (by decide) i hi)
  have env1 := here.after frame step
  have record := at_.record.after keep
  have base : c.sp + 56 + BitVec.ofNat 64 0 = c.sp + 56 := BitVec.add_zero _
  have span := held.high (off := 56) (n := 104) held.read (by change 56 + 104 ≤ 176; decide)
  have near := apart (k := 104) (by decide) (by decide) 0 104 (by decide)
  rw [base] at near
  obtain ⟨v, two, vpc, vlink, vsp, vg, vmem, v10, v11, v12, v13, v14, v15, v16, v17, v8⟩ :=
    proofInvoke (sp := c.sp - word 104) (r := u.regs)
      (env1.loaded _ (.tail _ (.tail _ (.head _)))).2
      (frame.code _ (.tail _ (.tail _ (.head _))))
      (by rw [ug, at_.thread]; exact guard)
      (by
        have := env1.bound
        rw [ug, at_.thread, usp, below (by decide)]
        omega)
      (by
        rw [usp, show (104 : Nat) = 24 + 80 from rfl, word, word, BitVec.ofNat_add,
          ← BitVec.sub_sub]
        exact (BitVec.sub_add_cancel _ _).symm)
      (write (by decide) (by decide) (by decide))
      (text (.tail _ (.tail _ (.head _))) (by decide) (by decide))
      (by rw [u10, at_.arg]; exact span)
      (by
        rw [u10, at_.arg, BitVec.toNat_add]
        simp only [BitVec.reduceToNat]
        change c.sp.toNat + 176 ≤ _ at high
        omega)
      (by rw [u10, at_.arg, BitVec.add_zero]; exact near)
      (by rw [u10, at_.arg]; exact record.tag)
  rw [← upc] at two
  refine ⟨v, one.trans two, ?_⟩
  obtain ⟨step', spare'⟩ := below_step (S := S) (V := V) (m := u.mem) (k := 104) frame (by decide)
    (by decide) (u.regs 1)
  have saved' : readLE (storeLE 8 u.mem (c.sp - word 104 + 0#64) (u.regs 1)) (c.sp - word 104) 8 =
      u.regs 1 := by
    rw [BitVec.add_zero]
    exact Scan.read_eight _ _ _
  have upper := below_read (m := u.mem) (v := u.regs 1) (c := c) (k := 104)
    (b := c.sp - word 24) (n := 8) (fun i hi => by
      rw [BitVec.toNat_sub, below (by decide), BitVec.toNat_add, below (by decide),
        BitVec.toNat_ofNat]
      omega)
  rw [← vmem] at step' spare' saved' upper
  have last := next.after step' fun i hi _ => spare' _ (away (by decide) (by decide) i hi)
  have env2 := env1.after frame step'
  rw [u10, at_.arg] at v10 v11 v12 v13 v14 v15 v16 v17 v8
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v10 v11 v12 v13 v14 v15 v16 v17 v8
  obtain ⟨fit, wide⟩ := c.ecdsa_fits S V
  have input {b : Word} {n : Nat} (h : Span ((c.area S V).Input p H v.mem) b n) :
      Span ((c.ecdsa.area V).Input p H v.mem) b n := h.mono fun _ h => h.callee held fit wide
  have own := (at_.own.mono fun _ h => h.after step).mono fun _ h => h.after step'
  have bytes := stored_after (stored_after at_.bytes.2 at_.bytes.1 at_.own step) at_.bytes.1
    (at_.own.mono fun _ h => h.after step) step'
  refine ⟨?_, last, saved'.trans ulink, upper.trans (saved.trans at_.back)⟩
  have cap {n : Nat} (h : n < 2 ^ 63) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  exact {
    pc := vpc
    back := vlink
    even := show (btcdRV64VerifySigCheckBase + 106 : Word) &&& ~~~1 =
      btcdRV64VerifySigCheckBase + 106 by decide
    stack := vsp
    thread := (vg.trans ug).trans at_.thread
    aligned := by
      change (c.sp - word 104).toNat % 8 = 0
      rw [below (by decide)]
      omega
    held := held.callee fit wide
    used := env2.used.callee held (by omega) wide
    guard := ⟨lined.2.2.2, input env2.guard⟩
    bound := by
      have := env2.bound
      change _ ≤ (c.sp - word 104).toNat
      rw [below (by decide)]
      change (readLE v.mem (c.thread + 16) 8).toNat + V.depth ≤ _
      omega
    barrier := ⟨input env2.barrier.1, env2.barrier.2⟩
    code := ⟨frame.code _ (.tail _ (.tail _ (.tail _ (.head _)))),
      (env2.loaded _ (.tail _ (.tail _ (.tail _ (.head _))))).2⟩
    image := fun x mem => ⟨(env2.image.2 x mem).1.callee held fit wide, (env2.image.2 x mem).2⟩
    keyAt := by
      rw [show v.regs 10 = _ from v10.trans record.key.1,
        show v.regs 11 = _ from v11.trans record.key.2.1,
        show v.regs 12 = _ from v12.trans record.key.2.2]
      exact ⟨rfl, by rw [cap env.caps.2.2]; exact env.caps.2, input env2.keyAt.1, env2.keyAt.2⟩
    derAt := by
      rw [show v.regs 13 = _ from v13.trans record.der.1,
        show v.regs 14 = _ from v14.trans record.der.2.1,
        show v.regs 15 = _ from v15.trans record.der.2.2]
      exact ⟨rfl, by rw [cap env.caps.1.2]; exact env.caps.1, input env2.derAt.1, env2.derAt.2⟩
    msgAt := by
      rw [show v.regs 16 = _ from v16.trans record.msg.1,
        show v.regs 17 = _ from v17.trans record.msg.2.1,
        show v.regs 8 = _ from v8.trans record.msg.2.2]
      have size := at_.bytes.1
      exact ⟨by rw [size]; rfl, by rw [size]; decide, by rw [size]; exact input own, bytes⟩
    size := at_.bytes.1
    limit := by
      have := frame.limit
      have := env.short
      rw [List.length_dropLast]
      omega
    room := by
      have := last.step.grown.room
      omega }

/-- From CheckSignature to the return of the ECDSA call. -/
theorem Submitted.check (at_ : Submitted p H S V c key sig.dropLast msg msgAt spent m t)
    (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c size sig.length) (room : spent + V.fee ≤ H.room m)
    (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (Checked H S V c (verdict key sig.dropLast msg) (spent + V.fee) m) t := by
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have high := (held.base held.write).1
  change c.sp.toNat + 176 ≤ _ at high
  obtain ⟨fit, wide⟩ := c.ecdsa_fits S V
  refine Served.block (at_.invoke env frame room) fun u ⟨entry, last, one, two⟩ => ?_
  refine (verifies _ _ _ _ _ entry).mono fun v reply => ?_
  have used := (env.after frame last.step).used
  have down : (c.sp - word 104).toNat = c.sp.toNat - 104 := StackArea.below_nat (by omega)
  have whole := (used.callee (k := 104) (d := 0) (n := 280) held (by omega) (by
    change 280 ≤ 104 + 176
    decide)).area
  have same (i : Nat) (hi : i < 280) (off : i < 8 ∨ 80 ≤ i) :
      v.mem (c.sp - word 104 + word i) = u.mem (c.sp - word 104 + word i) := by
    refine reply.kept _ (whole.2 i hi) ?_
    change 72 ≤ (c.sp - word 104 + word i - (c.sp - word 104 + 8)).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, down, word, BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  have shift (k i : Nat) (le : k ≤ 104) (hi : i < 280) :
      c.sp - word 104 + word (104 - k + i) = c.sp - word k + word i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, down, StackArea.below_nat (by omega), word, word,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have base : c.sp - word 0 = c.sp := BitVec.sub_zero _
  have step : (c.area S V).Step H V.fee u.mem v.mem := by
    refine .caller (k := 104) (d := V.depth) (n := 80) ⟨reply.grown, fun x safe off => ?_⟩ held
      fit wide
    refine reply.kept x safe ?_
    exact (held.callee fit wide).off_high (off := 8) (n := 72) off (Nat.le_refl _)
  have next := last.after step fun i hi place => by
    have eq := same (104 + i) (by omega) (by omega)
    rwa [show 104 + i = 104 - 0 + i from rfl, shift 0 i (by decide) (by omega), base] at eq
  have word_kept (k : Nat) (le : k ≤ 104) (off : k = 104 ∨ k ≤ 24) (up : 8 ≤ k) :
      readLE v.mem (c.sp - word k) 8 = readLE u.mem (c.sp - word k) 8 := by
    have eq := Spend.read_same (a := c.sp - word k) (size := 8) (off := 0) (count := 8)
      (m := u.mem) (heap := v.mem) (fun i hi => by
        have eq := same (104 - k + i) (by omega) (by omega)
        rwa [shift k i le (by omega)] at eq) (Nat.le_refl 8)
    simpa [word] using eq
  exact {
    toHeld := next
    pc := reply.pc
    stack := reply.stack
    thread := reply.thread
    bit := reply.bit
    links := ⟨(word_kept 104 (by decide) (by decide) (by decide)).trans one,
      (word_kept 24 (by decide) (by decide) (by decide)).trans two⟩ }

/-- From the return of the ECDSA call to the return of the method. -/
theorem Checked.leave {bit : Word} (at_ : Checked H S V c bit spent m t)
    (env : Env p H S V c code sig key method m) (frame : Frame p H S V c size width) :
    Served p lib (Answer H S V c bit spent m) t := by
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have lined := frame.aligned
  have here := env.after frame at_.step
  have deep {k : Nat} (small : k ≤ 240) : k ≤ (c.area S V).depth := by
    change k ≤ 240 + S.depth + V.depth
    omega
  have below {k : Nat} (small : k ≤ 240) : (c.sp - word k).toNat = c.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have read {k : Nat} (small : k ≤ 240) (up : 8 ≤ k) (even : k % 8 = 0) :
      DataAccess p.readable (c.sp - word k) 8 :=
    ⟨by rw [below small]; omega, held.low held.read (deep small) (by omega)⟩
  have one := proofLeaveCheck (r := t.regs) (m := t.mem) (ra := btcdRV64CheckSignatureBase + 54)
    (here.loaded _ (.tail _ (.tail _ (.head _)))).2 (frame.code _ (.tail _ (.tail _ (.head _))))
    at_.stack at_.links.1 (by decide) (read (by decide) (by decide) (by decide))
  rw [← at_.pc] at one
  obtain ⟨_, u, path, _, jump, upc, usp, ug, umem, u10⟩ := one
  refine .code (path.tail jump) ?_
  have back : c.sp - word 104 + 80 = c.sp - word 24 := by
    rw [show (104 : Nat) = 24 + 80 from rfl, word, word, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have two := proofLeaveDispatch (r := u.regs) (m := u.mem)
    (by rw [umem]; exact (here.loaded _ (.tail _ (.head _))).2) (frame.code _ (.tail _ (.head _)))
    (ra := btcdRV64BaseSigVerifierVerifyBase + 210) (usp.trans back)
    (by rw [umem]; exact at_.links.2) (by decide)
    (read (by decide) (by decide) (by decide))
  rw [← upc] at two
  obtain ⟨_, v, path, _, jump, vpc, vsp, vg, vmem, v10⟩ := two
  refine .code (path.tail jump) ?_
  have base := (held.base held.read).field 0 8 (by change 0 + 8 ≤ 176; decide)
  rw [show (c.area S V).sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _] at base
  have three := proofLeaveBase (r := v.regs) (m := v.mem)
    (by rw [vmem, umem]; exact (here.loaded _ (.head _)).2) (frame.code _ (.head _))
    (vsp.trans (BitVec.sub_add_cancel _ _)) (by rw [vmem, umem]; exact at_.link) frame.even
    ⟨lined.1, base⟩
  rw [← vpc] at three
  obtain ⟨_, w, path, _, jump, wpc, wsp, wg, wmem, w10⟩ := three
  refine .code (path.tail jump) (.done ?_)
  have mem : w.mem = t.mem := by rw [wmem, vmem, umem]
  exact {
    pc := wpc
    stack := wsp
    thread := by rw [wg, vg, ug]; exact at_.thread
    bit := by rw [w10, v10, u10]; exact at_.bit
    step := by rw [mem]; exact at_.step
    link := by rw [mem]; exact at_.caller }

/-- The digest that the method checks. -/
def signed (c : Call) (code sig : List UInt8) (method : UInt8) (m : Memory) : List UInt8 :=
  (legacyBody (findAndDelete code (pushEncoding sig)) (Spend.TxRead.body m (c.vm + 8)) c.index
    method.toUInt32).val

/-- What one call takes from the heap at most. -/
def callCost (H : GoHeap) (S V : Service) (c : Call) (code sig : List UInt8) (m : Memory) : Nat :=
  Removal.callCost H code sig +
    Legacy.callCost H S (findAndDelete code (pushEncoding sig)).length m (c.vm + 8) + V.fee

/-- Every run from the entry returns the ECDSA verdict over the legacy
signature hash. The script code must parse, as btcd's engine checks before it
runs a script. -/
theorem verify_run (entry : Entry c s) (env : Env p H S V c code sig key method s.mem)
    (frame : Frame p H S V c code.length sig.length) (parses : Spend.Parses code)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : callCost H S V c code sig s.mem ≤ H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (Answer H S V c (verdict key sig.dropLast (signed c code sig method s.mem))
      (callCost H S V c code sig s.mem) s.mem) s := by
  unfold callCost at room
  have short : (findAndDelete code (pushEncoding sig)).length ≤ code.length := by
    unfold findAndDelete
    split
    · exact le_rfl
    exact Script.findAndDeleteFrom_length_le _ _
  refine (entry.remove env frame (by omega) moves alloc).bind fun t removed => ?_
  refine (removed.digest env frame short (parses.deleted frame.limit) valid (by omega) moves alloc
    make copies hashes).bind fun u digested => ?_
  refine Served.block (digested.submit env frame) fun v submitted => ?_
  exact (submitted.check env frame room verifies).bind fun w checked => checked.leave env frame

/-- When the memory holds the spending transaction and the last signature byte
is the hash type, the verdict is the signature check of the Script rules. -/
theorem verdict_checkEcdsa {ctx : Script.SpendContext} (last : sig.getLast? = some method)
    (body : Spend.TxRead.body m (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index) :
    verdict key sig.dropLast (signed c code sig method m) =
      if ctx.checkEcdsa sig key (Script.ecdsaScriptCode .base code sig) .base then 1 else 0 := by
  unfold verdict signed Script.SpendContext.checkEcdsa
  rw [last, body, index]
  rfl

end BtcLean.Impl.ISA.RV64.BaseVerify
