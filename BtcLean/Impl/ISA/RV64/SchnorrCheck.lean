import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.SchnorrCalls
import BtcLean.Impl.ISA.RV64.TaprootReady
import BtcLean.Impl.ISA.SchnorrRecord

/-!
  # The dispatch of a Schnorr check in btcd on RV64

  The Taproot verifier describes its check in a record and calls
  checkSignature. Without a signature cache this function calls verifySigCheck,
  which selects SchnorrVerify by the kind in the record.

  Checked claims:
  * The call returns the BIP340 verdict over the three slices of the record.
  * It changes only the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g c link : Word}
  {D depth e fee most : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {key sig hash : List UInt8}

/-- A verdict in the low byte of the result register, after a return that
changed nothing visible. -/
def Judged (p : Permissions) (H : GoHeap) (fee : Nat) (verdict : Bool) (s t : State) : Prop :=
  Back s t ∧ t.regs 10 &&& 0xff = (if verdict then 1 else 0) ∧
    GoEffect p writerAssert H (s.regs 2) [] fee s.mem t.mem

/-- verifySigCheck loads the three slices of a Schnorr check. -/
theorem kindEnter (code : Linked p I start (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 80 ≤ D)
    (pc : s.pc = btcdRV64VerifySigCheckBase) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = c)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) start c key sig hash) :
    CheckedArrives p s fun u =>
      ReadyIn 80 [(0, 80)] p H (S - word 80) g (D - 80) I start start btcdRV64SchnorrVerifyBase
        [(0, 8, link)] 0 u ∧ u.regs 1 = btcdRV64VerifySigCheckBase + 68 ∧
        u.regs 10 = readLE start (c + 8) 8 ∧ u.regs 11 = word key.length ∧
        u.regs 12 = readLE start (c + 24) 8 ∧ u.regs 13 = readLE start (c + 32) 8 ∧
        u.regs 14 = word sig.length ∧ u.regs 15 = readLE start (c + 48) 8 ∧
        u.regs 16 = readLE start (c + 80) 8 ∧ u.regs 17 = word hash.length ∧
        u.regs 8 = readLE start (c + 96) 8 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)] [] 0
      s.mem := h.deeper (k := 80) deep rfl
  have base : S + -80 = S - word 80 := (BitVec.sub_eq_add_neg _ _).symm
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)] [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)]
        [(0, 8, w)] 0 q → Text.Mapped btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 80) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 80) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 80 + word 0 = S - word 80 from BitVec.add_zero _] at done
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt seat fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
  rv_window text ex
  have f (off : Nat) (fits : off + 8 ≤ 104) (even : off % 8 = 0) :
      DataAccess p.readable (c + word off) 8 :=
    (field record.span record.aligned off 8 fits (.inr rfl) even).1
  have at_ (off : Nat) (fits : off + 8 ≤ 104) :
      readLE m1 (c + word off) 8 = readLE start (c + word off) 8 :=
    seat.frame.read ((record.span.field off 8 fits).mono fun _ h => h.2)
  have r8 : readLE m1 (c + 8) 8 = _ := at_ 8 (by decide)
  have r24 : readLE m1 (c + 24) 8 = _ := at_ 24 (by decide)
  have r32 : readLE m1 (c + 32) 8 = _ := at_ 32 (by decide)
  have r48 : readLE m1 (c + 48) 8 = _ := at_ 48 (by decide)
  have r80 : readLE m1 (c + 80) 8 = _ := at_ 80 (by decide)
  have r96 : readLE m1 (c + 96) 8 = _ := at_ 96 (by decide)
  have r16 : readLE m1 (c + 16) 8 = word key.length := (at_ 16 (by decide)).trans record.sizes.1
  have r40 : readLE m1 (c + 40) 8 = word sig.length := (at_ 40 (by decide)).trans record.sizes.2.1
  have r88 : readLE m1 (c + 88) 8 = word hash.length := (at_ 88 (by decide)).trans record.sizes.2.2
  have first : Span (fun x => p.readable x ∧ I x) c 1 := by
    simpa [word] using record.span.field 0 1 (by decide)
  have kind : readLE m1 c 1 = 1 := by
    rw [seat.frame.read (first.mono fun _ h => h.2), readLE, readLE, BitVec.add_zero, record.kind]
    rfl
  rw [arg, kind]
  refine ⟨⟨Nat.mod_one _, first.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [arg, r8, r16, r24, r32, r40, r48, r80, r88, r96]
  exact ⟨f 8 (by decide) rfl, f 16 (by decide) rfl, f 24 (by decide) rfl, f 32 (by decide) rfl,
    f 40 (by decide) rfl, f 48 (by decide) rfl, f 80 (by decide) rfl, f 88 (by decide) rfl,
    f 96 (by decide) rfl, _, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩,
    by change _ + _ = _; decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- verifySigCheck returns the verdict of SchnorrVerify. -/
theorem kindLeave (code : Linked p I start (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (h : ReadyIn 80 [(0, 80)] p H sp g depth I start start (btcdRV64VerifySigCheckBase + 68)
      [(0, 8, link)] fee s) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 80 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have base : sp + word 0 = sp := BitVec.add_zero _
  have cell : readLE s.mem sp 8 = link := by
    have known := h.know (0, 8, _) (.head _)
    dsimp only at known
    rwa [base] at known
  have get : DataAccess p.readable sp 8 := by
    have got := h.get (q := word 0) (k := 8) (by decide)
    rwa [base] at got
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- verifySigCheck returns the BIP340 verdict for a Schnorr check. -/
theorem kindRun (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verify : Linked p I s.mem (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 80 ≤ D)
    (pc : s.pc = btcdRV64VerifySigCheckBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 10) key sig hash)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 10 + 8) 8 ≠ 0) (room : fee ≤ H.room s.mem) :
    Served p lib (Judged p H fee (Secp256k1.Schnorr.verify key hash sig) s) s := by
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (kindEnter code base (by omega) pc rfl rfl rfl rfl record)
    fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15, t16, t17, t8⟩ => ?_
  have inner := ht.locals.frame
  have now := inner.enter (d := e) (top := 80) (by dsimp only; omega) (Nat.le_refl _)
  refine (calls.verify I s.mem key sig hash t ⟨ht.pc, verify.now inner, by rw [t1]; decide,
      by rw [ht.stack, ht.thread]; exact now⟩ ?_ ?_ ?_ short.1 short.2 digest
      (by rw [t10]; exact full) (by have := ht.locals.effect.grown.room; omega)).run
    fun u ⟨ret, bit, effect⟩ => ?_
  · rw [ht.stack, t10, t11, t12]
    exact record.key.arg inner (by dsimp only; omega) (Nat.le_refl 80)
      (by rw [BitVec.add_assoc]; rfl)
  · rw [ht.stack, t13, t14, t15]
    exact record.sig.arg inner (by dsimp only; omega) (Nat.le_refl 80)
      (by rw [BitVec.add_assoc]; rfl)
  · rw [ht.stack, t16, t17, t8]
    exact record.hash.arg inner (by dsimp only; omega) (Nat.le_refl 80)
      (by rw [BitVec.add_assoc]; rfl)
  rw [ht.stack] at effect
  have locals := ht.locals.step (os := []) (rs := [(8, 72)]) effect (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(8, 72)], r.1 + r.2 ≤ 80; decide)
  rw [Nat.zero_add] at locals
  refine .block (kindLeave code ⟨ret.1.trans t1, ret.2.1.trans ht.stack, ret.2.2.trans ht.thread,
    locals⟩ even) fun v ⟨vpc, v2, v27, v10, vm⟩ => .done ⟨⟨vpc, ?_, v27⟩, by rw [v10, bit], ?_⟩
  · exact v2.trans (BitVec.sub_add_cancel _ _)
  rw [vm]
  exact ((locals.forget (List.forall_mem_nil _)).higher (k := 80) (a := ⟨s.regs 2, D, 0⟩)
    (area := []) (l := []) frame (by dsimp only; omega)).effect

/-- Without a cache checkSignature passes the record on. The frame may track any
type assertion caches. -/
theorem checkEntered {C : GoAssert}
    (code : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (h : GoLocals C p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 24 ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (cache : s.regs 10 = 0) (arg : s.regs 11 = c) :
    CheckedArrives p s fun u =>
      (u.pc = btcdRV64VerifySigCheckBase ∧ u.regs 2 = S - word 24 ∧ u.regs 27 = g ∧
        GoLocals C p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [(0, 8, link)] 0
          u.mem) ∧ u.regs 1 = btcdRV64CheckSignatureBase + 54 ∧ u.regs 10 = c := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals C p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0
      s.mem := h.deeper (k := 24) deep rfl
  have base : S + -24 = S - word 24 := (BitVec.sub_eq_add_neg _ _).symm
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals C p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0 m)
      (run : ∀ q, GoLocals C p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)]
        [(0, 8, w)] 0 q → Text.Mapped btcdRV64CheckSignatureBase btcdRV64CheckSignature q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 24) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 24) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 24 + word 0 = S - word 24 from BitVec.add_zero _] at done
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt seat fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
  rv_window text ex
  rw [cache, ite_eq_left (by decide)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide, arg⟩

/-- Without a cache checkSignature passes the record on. -/
theorem checkEnter (code : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 24 ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (cache : s.regs 10 = 0) (arg : s.regs 11 = c) :
    CheckedArrives p s fun u =>
      ReadyIn 24 [(0, 24)] p H (S - word 24) g (D - 24) I start start btcdRV64VerifySigCheckBase
        [(0, 8, link)] 0 u ∧ u.regs 1 = btcdRV64CheckSignatureBase + 54 ∧ u.regs 10 = c :=
  have ⟨u, path, ⟨pc, stack, thread, locals⟩, more⟩ :=
    checkEntered code h deep pc stack thread ret cache arg
  ⟨u, path, ⟨pc, stack, thread, locals⟩, more⟩

/-- checkSignature returns the verdict of verifySigCheck. -/
theorem checkLeave (code : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (h : ReadyIn 24 [(0, 24)] p H sp g depth I start start (btcdRV64CheckSignatureBase + 54)
      [(0, 8, link)] fee s) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have base : sp + word 0 = sp := BitVec.add_zero _
  have cell : readLE s.mem sp 8 = link := by
    have known := h.know (0, 8, _) (.head _)
    dsimp only at known
    rwa [base] at known
  have get : DataAccess p.readable sp 8 := by
    have got := h.get (q := word 0) (k := 8) (by decide)
    rwa [base] at got
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- Without a signature cache checkSignature returns the BIP340 verdict for a
Schnorr check. -/
theorem checkRun (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verify : Linked p I s.mem (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 104 ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cache : s.regs 10 = 0)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key sig hash)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 11 + 8) 8 ≠ 0) (room : fee ≤ H.room s.mem) :
    Served p lib (Judged p H fee (Secp256k1.Schnorr.verify key hash sig) s) s := by
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (checkEnter check base (by omega) pc rfl rfl rfl cache rfl)
    fun t ⟨ht, t1, t10⟩ => ?_
  have inner := ht.locals.frame
  have now {x : Word × Array (BitVec 8)} (h : Linked p I s.mem x) : Linked p I t.mem x :=
    ⟨h.1, h.2.1, h.now inner⟩
  have same {b : Word} {n : Nat} (span : Span I b n) : readLE t.mem b n = readLE s.mem b n :=
    inner.read span
  refine (kindRun (D := D - 24) (now code) (now verify) calls (by
      rw [ht.stack, ht.thread]
      exact (inner.enter (d := D - 24) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).rebase)
    ht.locals.cached (by omega) ht.pc (by rw [t1]; decide) (by
      rw [t10]; exact record.kept (fun x h => inner.same x h.2)) short digest (by
      rw [t10]
      exact fun size =>
        (same ((record.span.field 8 8 (by decide)).mono fun _ h => h.2)).trans_ne (full size))
    (by have := ht.locals.effect.grown.room; omega)).bind
    fun u ⟨ret, bit, effect⟩ => ?_
  rw [ht.stack] at effect
  have locals := ht.locals.step (os := []) (rs := []) effect (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (fun _ no => by cases no)
  rw [Nat.zero_add] at locals
  refine RV64.Served.block (checkLeave check
    ⟨ret.1.trans t1, ret.2.1.trans ht.stack, ret.2.2.trans ht.thread, locals⟩ even)
    fun v ⟨vpc, v2, v27, v10, vm⟩ => .done ⟨⟨vpc, ?_, v27⟩, by rw [v10, bit], ?_⟩
  · exact v2.trans (BitVec.sub_add_cancel _ _)
  rw [vm]
  exact ((locals.forget (List.forall_mem_nil _)).higher (k := 24) (a := ⟨s.regs 2, D, 0⟩)
    (area := []) (l := []) frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.Taproot
