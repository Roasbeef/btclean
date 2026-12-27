import BtcLean.Impl.ISA.RV64.EcdsaCode
import BtcLean.Impl.ISA.RV64.EcdsaRecord
import BtcLean.Impl.ISA.RV64.SavedStackGet
import BtcLean.Impl.ISA.RV64.SchnorrCheck
import BtcLean.Impl.ISA.RV64.WitnessSigCheckReplied
import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The dispatch of an ECDSA check in btcd on RV64

  The segwit verifier describes its check in a record and calls
  checkSignature. Without a signature cache this function calls verifySigCheck,
  which selects ecdsaVerify by the kind in the record.

  Checked claims:
  * The call returns the ECDSA verdict over the three slices of the record.
  * It changes only the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {S sp g c link : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {key der hash : List UInt8}

/-- verifySigCheck loads the three slices of an ECDSA check. -/
theorem kindEnter {C : GoAssert}
    (code : Linked p I start (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (h : GoLocals C p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 80 ≤ D)
    (pc : s.pc = btcdRV64VerifySigCheckBase) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = c)
    (record : EcdsaRecord (fun x => p.readable x ∧ I x) start c key der hash) :
    CheckedArrives p s fun u =>
      (u.pc = btcdRV64ECDSAVerifyBase ∧ u.regs 2 = S - word 80 ∧ u.regs 27 = g ∧
        GoLocals C p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)] [(0, 8, link)] 0
          u.mem) ∧ u.regs 1 = btcdRV64VerifySigCheckBase + 106 ∧
        u.regs 10 = readLE start (c + 8) 8 ∧ u.regs 11 = word key.length ∧
        u.regs 12 = readLE start (c + 24) 8 ∧ u.regs 13 = readLE start (c + 32) 8 ∧
        u.regs 14 = word der.length ∧ u.regs 15 = readLE start (c + 48) 8 ∧
        u.regs 16 = readLE start (c + 80) 8 ∧ u.regs 17 = word hash.length ∧
        u.regs 8 = readLE start (c + 96) 8 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals C p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)] [] 0
      s.mem := h.deeper (k := 80) deep rfl
  have base : S + -80 = S - word 80 := (BitVec.sub_eq_add_neg _ _).symm
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals C p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)] [] 0 m)
      (run : ∀ q, GoLocals C p H ⟨S - word 80, D - 80, 80⟩ g I start start [(0, 80)]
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
  have r40 : readLE m1 (c + 40) 8 = word der.length := (at_ 40 (by decide)).trans record.sizes.2.1
  have r88 : readLE m1 (c + 88) 8 = word hash.length := (at_ 88 (by decide)).trans record.sizes.2.2
  have first : Span (fun x => p.readable x ∧ I x) c 1 := by
    simpa [word] using record.span.field 0 1 (by decide)
  have kind : readLE m1 c 1 = 0 := by
    rw [seat.frame.read (first.mono fun _ h => h.2), readLE, readLE, BitVec.add_zero, record.kind]
    rfl
  rw [arg, kind]
  refine ⟨⟨Nat.mod_one _, first.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [arg, r8, r16, r24, r32, r40, r48, r80, r88, r96]
  exact ⟨f 8 (by decide) rfl, f 16 (by decide) rfl, f 24 (by decide) rfl, f 32 (by decide) rfl,
    f 40 (by decide) rfl, f 48 (by decide) rfl, f 80 (by decide) rfl, f 88 (by decide) rfl,
    f 96 (by decide) rfl, _, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩,
    by change _ + _ = _; decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A slice of the record as an argument of ecdsaVerify. -/
theorem sliceArg {a : StackArea} {m : Memory} {q cap : Word} {bytes : List UInt8}
    (h : SliceAt (fun x => p.readable x ∧ I x) start q bytes) (f : GoFrame p H a g I start m)
    (at_ : cap = readLE start (q + 16) 8) (small : cap.toNat < 2 ^ 63) :
    Ecdsa.Slice (a.Input p H m) m (readLE start q 8) (word bytes.length) cap bytes where
  size := rfl
  room := ⟨by rw [at_]; exact h.room.1, small⟩
  span := h.span.mono fun x ⟨read, mem⟩ => ⟨read, f.off x mem, f.safe x mem⟩
  bytes := by
    have fits := h.room
    rw [← at_] at fits
    have len : (word bytes.length).toNat = bytes.length := Nat.mod_eq_of_lt (by omega)
    intro i hi
    rw [f.same _ (h.span.2 i hi).2]
    have eq := h.bytes
    have at_ : (ShaReply.argument start (readLE start q 8) (word bytes.length))[i]'(by
        rw [eq]; exact hi) = bytes[i] := by simp only [eq]
    simp only [ShaReply.argument, List.getElem_ofFn] at at_
    rw [← at_]

/-- The state at the call of ecdsaVerify satisfies its requirements. -/
theorem kindAsks (given : EcdsaCode p I V start)
    (at_ : s.pc = btcdRV64ECDSAVerifyBase ∧ s.regs 2 = sp ∧ s.regs 27 = g)
    (h : GoFrame p H ⟨sp, D, 80⟩ g I start s.mem)
    (deep : V.depth ≤ D) (ret : s.regs 1 = btcdRV64VerifySigCheckBase + 106)
    (r10 : s.regs 10 = readLE start (c + 8) 8) (r11 : s.regs 11 = word key.length)
    (r12 : s.regs 12 = readLE start (c + 24) 8) (r13 : s.regs 13 = readLE start (c + 32) 8)
    (r14 : s.regs 14 = word der.length) (r15 : s.regs 15 = readLE start (c + 48) 8)
    (r16 : s.regs 16 = readLE start (c + 80) 8) (r17 : s.regs 17 = word hash.length)
    (r8 : s.regs 8 = readLE start (c + 96) 8)
    (record : EcdsaRecord (fun x => p.readable x ∧ I x) start c key der hash)
    (short : key.length ≤ 520 ∧ der.length < 520) (digest : hash.length = 32)
    (room : V.fee ≤ H.room s.mem) :
    Ecdsa.Entry p H V ⟨sp, g, btcdRV64VerifySigCheckBase + 106⟩ key der hash s := by
  have f : GoFrame p H ⟨sp, V.depth, 80⟩ g I start s.mem :=
    h.enter (d := V.depth) (top := 80) deep (Nat.le_refl _)
  have input {b : Word} {n : Nat} (read : Span p.readable b n) (span : Span I b n) :
      Span (StackArea.Input p H ⟨sp, V.depth, 80⟩ s.mem) b n :=
    ⟨read.1, fun i hi => ⟨read.2 i hi, f.off _ (span.2 i hi), f.safe _ (span.2 i hi)⟩⟩
  exact {
    pc := at_.1
    back := ret
    even := by
      change (btcdRV64VerifySigCheckBase + 106) &&& ~~~1 = btcdRV64VerifySigCheckBase + 106
      decide
    stack := at_.2.1
    thread := at_.2.2
    aligned := f.aligned
    held := f.held
    used := f.used
    guard := ⟨f.guard.1, input f.guard.2.1 f.guard.2.2⟩
    bound := by
      rw [f.read f.guard.2.2]
      exact f.bound
    barrier := ⟨input given.barrier.1 given.barrier.2.1,
      (f.read given.barrier.2.1).trans given.barrier.2.2⟩
    code := ⟨given.code.1, given.code.now f⟩
    image := fun x mem => by
      obtain ⟨read, inside, eq⟩ := given.image x mem
      exact ⟨⟨read, f.off x inside, f.safe x inside⟩, (f.same x inside).trans eq⟩
    keyAt := by
      rw [r10, r11, r12]
      exact sliceArg record.key f (by rw [BitVec.add_assoc]; rfl) record.caps.1
    derAt := by
      rw [r13, r14, r15]
      exact sliceArg record.der f (by rw [BitVec.add_assoc]; rfl) record.caps.2.1
    msgAt := by
      rw [r16, r17, r8]
      exact sliceArg record.hash f (by rw [BitVec.add_assoc]; rfl) record.caps.2.2
    size := digest
    limit := short
    room := room }

/-- verifySigCheck returns the verdict of ecdsaVerify. -/
theorem kindBack (f : GoFrame p H ⟨sp, D, 80⟩ g I start s.mem)
    (linked : Linked p I start (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (pc : s.pc = btcdRV64VerifySigCheckBase + 106)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = g) (cell : readLE s.mem sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 80 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc pc ?_
  have text := linked.now f
  have ex := linked.1
  dsimp only at text ex
  have get := f.load (off := 0) (by dsimp only; omega) rfl
  rw [show (⟨sp, D, 80⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _] at get
  rv_window text ex
  simp only [stack, cell]
  exact ⟨get, even, trivial, thread, trivial⟩

/-- checkSignature returns the verdict of verifySigCheck. -/
theorem checkBack (f : GoFrame p H ⟨sp, D, 24⟩ g I start s.mem)
    (linked : Linked p I start (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (pc : s.pc = btcdRV64CheckSignatureBase + 54)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = g) (cell : readLE s.mem sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc pc ?_
  have text := linked.now f
  have ex := linked.1
  dsimp only at text ex
  have get := f.load (off := 0) (by dsimp only; omega) rfl
  rw [show (⟨sp, D, 24⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _] at get
  rv_window text ex
  simp only [stack, cell]
  exact ⟨get, even, trivial, thread, trivial⟩

/-- A callee that leaves all bytes in use alone gives the same for its caller. -/
theorem Replied.lower {C : GoAssert} {k fee : Nat} {bit : Bool} {m0 : Memory} {t u v : State}
    (h : Replied H fee bit t u) (f : GoFrame p H ⟨S, D, 0⟩ g I start m0) (le : k ≤ D)
    (stack : t.regs 2 = S - word k) (effect : GoEffect p C H S [] 0 m0 t.mem)
    (mem : v.mem = u.mem) :
    H.Grown fee m0 v.mem ∧ ∀ x, H.Safe S m0 x → v.mem x = m0 x := by
  rw [mem]
  refine ⟨by have := effect.grown.trans h.grown; rwa [Nat.zero_add] at this, fun x safe => ?_⟩
  rw [h.kept x (by rw [stack]; exact f.held.safe (safe.grown effect.grown) le)]
  exact effect.kept x safe fun _ no => by cases no

/-- The frame of the caller after such a callee. -/
theorem Replied.frame {fee top : Nat} {bit : Bool} {t u : State} (h : Replied H fee bit t u)
    (f : GoFrame p H ⟨t.regs 2, D, top⟩ g I start t.mem) :
    GoFrame p H ⟨t.regs 2, D, top⟩ g I start u.mem :=
  SavedStack.GoFrame.stepped f (spent := fee) ⟨h.grown, fun x safe _ => h.kept x safe⟩

/-- An ECDSA check does not use the caches of type assertions, so its frames
track none. -/
abbrev noAssert : GoAssert := ⟨[], 0, 0, 0⟩

/-- verifySigCheck returns the ECDSA verdict. -/
theorem kindRun (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verifies : Ecdsa.Verifies p lib H V) (given : EcdsaCode p I V s.mem)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (deep : V.depth + 80 ≤ D)
    (pc : s.pc = btcdRV64VerifySigCheckBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (record : EcdsaRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 10) key der hash)
    (short : key.length ≤ 520 ∧ der.length < 520) (digest : hash.length = 32)
    (room : V.fee ≤ H.room s.mem) :
    Served p lib (Replied H V.fee (Secp256k1.Ecdsa.verifyEncoded false key der hash) s) s := by
  have base : GoLocals noAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩
  refine .block (kindEnter code base (by omega) pc rfl rfl rfl rfl record)
    fun t ⟨⟨tpc, t2, t27, ht⟩, t1, t10, t11, t12, t13, t14, t15, t16, t17, t8⟩ => ?_
  have inner := ht.frame
  have effect := ((ht.forget (List.forall_mem_nil _)).higher (k := 80)
    (a := ⟨s.regs 2, D, 0⟩) (area := []) (l := []) frame (by dsimp only; omega)).effect
  have asks := kindAsks given ⟨tpc, t2, t27⟩ inner (by omega) t1 t10 t11 t12 t13 t14 t15 t16
    t17 t8 record short digest (by have := effect.grown.room; omega)
  refine (verifies _ _ _ _ _ asks).bind fun u reply => ?_
  have slots {x : Word} (away : 80 ≤ (x - (s.regs 2 - word 80)).toNat ∨
      (x - (s.regs 2 - word 80)).toNat < 8) :
      72 ≤ (x - (s.regs 2 - word 80 + 8)).toNat := by
    have := x.isLt
    have := (s.regs 2 - word 80).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add]
    rw [BitVec.toNat_sub] at away
    simp only [BitVec.reduceToNat]
    omega
  have step : StackArea.Step H ⟨s.regs 2 - word 80, D - 80, 80⟩ V.fee t.mem u.mem :=
    ⟨reply.grown, fun x safe off => reply.kept x safe (slots (.inl
      (inner.held.off_base off (Nat.le_refl _))))⟩
  have known := ht.holds (0, 8, _) (.head _)
  dsimp only at known
  rw [show s.regs 2 - word 80 + word 0 = s.regs 2 - word 80 from BitVec.add_zero _] at known
  have cell : readLE u.mem (s.regs 2 - word 80) 8 = s.regs 1 := by
    refine Eq.trans ?_ known
    refine Spend.read_same (a := s.regs 2 - word 80) (size := 8) (off := 0) (count := 8)
      (fun i hi => ?_) (Nat.le_refl 8) |> fun eq => by simpa [word] using eq
    have safe := inner.used.area.2 i (by dsimp only; omega)
    refine reply.kept _ safe (slots (.inr ?_))
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  refine RV64.Served.block (kindBack (SavedStack.GoFrame.stepped inner step) code reply.pc
      reply.stack reply.thread cell even)
    fun v ⟨vpc, v2, v27, v10, vm⟩ => .done ⟨⟨vpc, ?_, v27⟩, by rw [v10]; exact reply.bit, ?_, ?_⟩
  · exact v2.trans (BitVec.sub_add_cancel _ _)
  · have := effect.grown.trans reply.grown
    rwa [Nat.zero_add, ← vm] at this
  intro x safe
  have low := frame.held.deep
  dsimp only at low
  have down : (s.regs 2 - word 80).toNat = (s.regs 2).toNat - 80 := StackArea.below_nat (by omega)
  rw [vm, reply.kept x (frame.held.safe (safe.grown effect.grown) (by dsimp only; omega))
    (slots (.inl ?_))]
  · exact effect.kept x safe fun _ no => by cases no
  have := safe.high
  have := x.isLt
  have := (s.regs 2).isLt
  rw [BitVec.toNat_sub, down]
  omega

/-- Without a signature cache checkSignature returns the ECDSA verdict. -/
theorem checkRun (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verifies : Ecdsa.Verifies p lib H V) (given : EcdsaCode p I V s.mem)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (deep : V.depth + 104 ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cache : s.regs 10 = 0)
    (record : EcdsaRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key der hash)
    (short : key.length ≤ 520 ∧ der.length < 520) (digest : hash.length = 32)
    (room : V.fee ≤ H.room s.mem) :
    Served p lib (Replied H V.fee (Secp256k1.Ecdsa.verifyEncoded false key der hash) s) s := by
  have base : GoLocals noAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩
  refine .block (checkEntered check base (by omega) pc rfl rfl rfl cache rfl)
    fun t ⟨⟨tpc, t2, t27, ht⟩, t1, t10⟩ => ?_
  have inner := ht.frame
  have effect := ((ht.forget (List.forall_mem_nil _)).higher (k := 24)
    (a := ⟨s.regs 2, D, 0⟩) (area := []) (l := []) frame (by dsimp only; omega)).effect
  have whole : GoFrame p H ⟨t.regs 2, D - 24, 24⟩ (s.regs 27) I s.mem t.mem := by
    rw [t2]
    exact inner
  refine (kindRun (D := D - 24) (linkedMore code (fun _ => id) inner.same)
      verifies (given.now (fun _ => id) inner.same) (by
      rw [t27]
      exact (whole.enter (d := D - 24) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).rebase)
    (by omega) tpc (by rw [t1]; decide) (by
      rw [t10]; exact record.kept (fun x h => inner.same x h.2)) short digest
    (by have := effect.grown.room; omega)).bind fun u reply => ?_
  have known := ht.holds (0, 8, _) (.head _)
  dsimp only at known
  rw [show s.regs 2 - word 24 + word 0 = s.regs 2 - word 24 from BitVec.add_zero _,
    ← t2] at known
  have cell : readLE u.mem (t.regs 2) 8 = s.regs 1 := by
    refine Eq.trans ?_ known
    refine Spend.read_same (a := t.regs 2) (size := 8) (off := 0) (count := 8)
      (fun i hi => ?_) (Nat.le_refl 8) |> fun eq => by simpa [word] using eq
    exact reply.kept _ (whole.used.area.2 i (by dsimp only; omega))
  refine RV64.Served.block (checkBack (reply.frame whole) check (reply.back.1.trans t1)
      reply.back.2.1 (reply.back.2.2.trans t27) cell even)
    fun v ⟨vpc, v2, v27, v10, vm⟩ => .done ⟨⟨vpc, ?_, v27⟩, by rw [v10]; exact reply.bit,
      (reply.lower frame (by omega) t2 effect vm).1,
      (reply.lower frame (by omega) t2 effect vm).2⟩
  rw [v2, t2]
  exact BitVec.sub_add_cancel _ _

end BtcLean.Impl.ISA.RV64.WitnessVerify
