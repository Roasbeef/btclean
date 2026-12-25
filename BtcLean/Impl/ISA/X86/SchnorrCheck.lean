import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.SchnorrRecord
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.ReadyCall
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TaprootStage

/-!
  # The dispatch of a Schnorr check in btcd on x86-64

  The Taproot verifier describes its check in a record and calls
  checkSignature. Without a signature cache this function calls verifySigCheck,
  which selects SchnorrVerify by the kind in the record.

  Checked claims:
  * The call returns the BIP340 verdict over the three slices of the record.
  * It changes only the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
def Judged (p : Permissions) (H : GoHeap) (fee : Nat) (link S g : Word) (first : Memory)
    (verdict : Bool) (t : State) : Prop :=
  Runs link S g t ∧ t.regs 0 &&& 0xff = (if verdict then 1 else 0) ∧
    GoEffect p writerAssert H S [] fee first t.mem

/-- verifySigCheck loads the three slices of a Schnorr check. -/
theorem kindEnter (user : Canonical p)
    (code : Linked p I start (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 96 ≤ D)
    (call : Calls btcdAMD64VerifySigCheckBase link S g s) (arg : s.regs 0 = c)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) start c key sig hash) :
    CheckedArrives p s fun u =>
      ReadyIn 88 [(0, 88)] p H (S - word 88) g (D - 88) I start start
        (Calls btcdAMD64SchnorrVerifyBase (btcdAMD64VerifySigCheckBase + 63) (S - word 88) g)
        [(80, 8, link)] 0 u ∧
        u.regs 0 = readLE start (c + 8) 8 ∧ u.regs 3 = word key.length ∧
        u.regs 1 = readLE start (c + 24) 8 ∧ u.regs 7 = readLE start (c + 32) 8 ∧
        u.regs 6 = word sig.length ∧ u.regs 8 = readLE start (c + 48) 8 ∧
        u.regs 9 = readLE start (c + 80) 8 ∧ u.regs 10 = word hash.length ∧
        u.regs 11 = readLE start (c + 96) 8 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 88 + word 72 := by simp only [word]; bv_decide
  have base : S - word 88 + word 72 - 72 = S - word 88 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 88, D - 88, 88⟩ g I start start [(0, 88)]
      [(80, 8, link)] 0 s.mem := opened call h 88 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 72 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(80, 8, link)]) fun _ => .tail _
  have f (off : Nat) (fits : off + 8 ≤ 104) : UserSpan p.readable (c + word off) 8 :=
    (field user record.span off 8 fits).1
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
  x86_block text
  simp only [zeroAdd, addZero, arg, kind]
  refine ⟨user.read (first.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, arg, base, r8, r16, r24, r32, r40, r48, r80, r88, r96]
  exact ⟨f 8 (by decide), f 16 (by decide), f 24 (by decide), f 32 (by decide),
    f 40 (by decide), f 48 (by decide), f 80 (by decide), f 88 (by decide),
    f 96 (by decide), below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := m1) (enters% run) (by decide), by exact seat.called (by omega)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- verifySigCheck returns the verdict of SchnorrVerify. -/
theorem kindLeave (user : Canonical p)
    (code : Linked p I start (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (h : ReadyIn 88 [(0, 88)] p H sp g depth I start start
      (Runs (btcdAMD64VerifySigCheckBase + 63) sp g) [(80, 8, link)] fee s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 88) g t ∧ t.regs 0 = s.regs 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 80) 8 = link := h.know (80, 8, _) (.head _)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 72) (by decide), h.get user (q := 80) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- verifySigCheck returns the BIP340 verdict for a Schnorr check. -/
theorem kindRun (user : Canonical p)
    (code : Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (verify : Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee) (frame : GoFrame p H ⟨S, D, 0⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 96 ≤ D)
    (call : Calls btcdAMD64VerifySigCheckBase link S g s)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 0) key sig hash)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 0 + 8) 8 ≠ 0) (room : fee ≤ H.room s.mem) :
    Served p lib (Judged p H fee link S g s.mem (Secp256k1.Schnorr.verify key hash sig)) s := by
  have base : GoLocals writerAssert p H ⟨S, D, 0⟩ g I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (kindEnter user code base (by omega) call rfl record)
    fun t ⟨ht, t0, t3, t1, t7, t6, t8, t9, t10, t11⟩ => ?_
  have start := ht.run.enter (d := e) (slots := 80) ht.locals.frame verify (by omega) (by decide)
  have inner := start.frame
  refine (calls.verify I s.mem key sig hash t start ?_ ?_ ?_ short.1 short.2 digest
      (by rw [t0]; exact full) (by have := ht.locals.effect.grown.room; omega)).run
    fun u ⟨ret, bit, effect⟩ => ?_
  · rw [t0, t3, t1]
    exact record.key.arg inner (Nat.le_refl _) (Nat.le_refl _) (by rw [BitVec.add_assoc]; rfl)
  · rw [t7, t6, t8]
    exact record.sig.arg inner (Nat.le_refl _) (Nat.le_refl _) (by rw [BitVec.add_assoc]; rfl)
  · rw [t9, t10, t11]
    exact record.hash.arg inner (Nat.le_refl _) (Nat.le_refl _) (by rw [BitVec.add_assoc]; rfl)
  have hu := ht.reply (by omega) ret effect (of_decide_eq_true rfl) (by decide) (by decide)
  rw [Nat.zero_add] at hu
  refine .block (kindLeave user code hu call.canonical) fun v ⟨vr, v0, vm⟩ =>
    .done ⟨?_, by rw [v0, bit], ?_⟩
  · rwa [show S - word 88 + 88 = S from BitVec.sub_add_cancel _ _] at vr
  rw [vm]
  exact (closed (k := 88) (T := 0) (area := []) hu.locals frame (by omega)).effect

/-- Without a cache checkSignature passes the record on. -/
theorem checkEnter (user : Canonical p)
    (code : Linked p I start (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 40 ≤ D)
    (call : Calls btcdAMD64CheckSignatureBase link S g s) (cache : s.regs 0 = 0)
    (arg : s.regs 3 = c) :
    CheckedArrives p s fun u =>
      ReadyIn 32 [(0, 32)] p H (S - word 32) g (D - 32) I start start
        (Calls btcdAMD64VerifySigCheckBase (btcdAMD64CheckSignatureBase + 38) (S - word 32) g)
        [(24, 8, link)] 0 u ∧ u.regs 0 = c := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 32 + word 16 := by simp only [word]; bv_decide
  have base : S - word 32 + word 16 - 16 = S - word 32 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 32, D - 32, 32⟩ g I start start [(0, 32)]
      [(24, 8, link)] 0 s.mem := opened call h 32 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(24, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [cache]
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [base]
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := m1) (enters% run) (by decide), by exact seat.called (by omega)⟩, arg⟩

/-- checkSignature returns the verdict of verifySigCheck. -/
theorem checkLeave (user : Canonical p)
    (code : Linked p I start (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (h : ReadyIn 32 [(0, 32)] p H sp g depth I start start
      (Runs (btcdAMD64CheckSignatureBase + 38) sp g) [(24, 8, link)] fee s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 32) g t ∧ t.regs 0 = s.regs 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 24) 8 = link := h.know (24, 8, _) (.head _)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 16) (by decide), h.get user (q := 24) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- Without a signature cache checkSignature returns the BIP340 verdict for a
Schnorr check. -/
theorem checkRun (user : Canonical p)
    (check : Linked p I s.mem (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature))
    (code : Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (verify : Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee) (frame : GoFrame p H ⟨S, D, 0⟩ g I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 128 ≤ D)
    (call : Calls btcdAMD64CheckSignatureBase link S g s) (cache : s.regs 0 = 0)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 3) key sig hash)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 3 + 8) 8 ≠ 0) (room : fee ≤ H.room s.mem) :
    Served p lib (Judged p H fee link S g s.mem (Secp256k1.Schnorr.verify key hash sig)) s := by
  have base : GoLocals writerAssert p H ⟨S, D, 0⟩ g I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (checkEnter user check base (by omega) call cache rfl) fun t ⟨ht, t0⟩ => ?_
  have inner := ht.locals.frame
  have now {x : Word × Array (BitVec 8)} (h : Linked p I s.mem x) : Linked p I t.mem x :=
    ⟨h.1, h.2.1, h.now inner⟩
  have same {b : Word} {n : Nat} (span : Span I b n) : readLE t.mem b n = readLE s.mem b n :=
    inner.read span
  refine .bind (kindRun (D := D - 32) user (now code) (now verify) calls
    (inner.enter (d := D - 32) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).rebase
    ht.locals.cached (by omega) ht.run (by
      rw [t0]; exact record.kept (fun x h => inner.same x h.2)) short digest (by
      rw [t0]
      exact fun size =>
        (same ((record.span.field 8 8 (by decide)).mono fun _ h => h.2)).trans_ne (full size))
    (by have := ht.locals.effect.grown.room; omega))
    fun u ⟨ret, bit, effect⟩ => ?_
  have locals := ht.locals.step (os := []) (rs := []) effect (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (fun _ no => by cases no)
  rw [Nat.zero_add] at locals
  refine Served.block (checkLeave user check ⟨ret, locals⟩ call.canonical)
    fun v ⟨vr, v0, vm⟩ => .done ⟨?_, by rw [v0, bit], ?_⟩
  · rwa [show S - word 32 + 32 = S from BitVec.sub_add_cancel _ _] at vr
  rw [vm]
  exact (closed (k := 32) (T := 0) (area := []) locals frame (by omega)).effect

end BtcLean.Impl.ISA.X86.Taproot
