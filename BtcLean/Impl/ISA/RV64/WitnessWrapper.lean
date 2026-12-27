import BtcLean.Impl.ISA.RV64.WitnessVerifyRun

/-!
  # The call of the segwit verifier in btcd on RV64

  OP_CHECKSIG calls Verify through a wrapper that selects the method by the
  tag of the verifier. Tag 2 is the segwit verifier.

  Checked claims:
  * With tag 2 the wrapper returns the ECDSA verdict over the BIP143 signature
    hash.
  * No byte that the caller uses changes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of the wrapper. -/
abbrev wrapper : Word := btcdRV64SigVerifierVerifyBase

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {S sp g c vm link : Word}
  {D e fee i : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {v : Segwit.Args} {key der raw : List UInt8}

/-- The wrapper passes the verifier behind the tag. -/
theorem wrapperEnter (code : Linked p I start (wrapper, btcdRV64SigVerifierVerify))
    (h : GoLocals writerAssert p H ⟨S, D, 0⟩ g I start start [] [] 0 s.mem) (deep : 24 ≤ D)
    (pc : s.pc = wrapper) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = c)
    (tag : (p.readable c ∧ I c) ∧ start c = 2) :
    CheckedArrives p s fun u =>
      ReadyIn 24 [(0, 24)] p H (S - word 24) g (D - 24) I start start segwitMethod
        [(0, 8, link)] 0 u ∧ u.regs 1 = wrapper + 54 ∧ u.regs 10 = c + 8 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0
      s.mem := h.deeper (k := 24) deep rfl
  have base : S + -24 = S - word 24 := (BitVec.sub_eq_add_neg _ _).symm
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)] [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 24, D - 24, 24⟩ g I start start [(0, 24)]
        [(0, 8, w)] 0 q → Text.Mapped wrapper btcdRV64SigVerifierVerify q →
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
  have kind : readLE m1 c 1 = 2 := by
    rw [readLE, readLE, BitVec.add_zero, seat.frame.same _ tag.1.2, tag.2]
    rfl
  have one : Span p.readable c 1 := ⟨by have := c.isLt; omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show c + BitVec.ofNat 64 0 = c from BitVec.add_zero _]
    exact tag.1.1⟩
  rw [arg, kind]
  refine ⟨⟨Nat.mod_one _, one⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    congrArg (· + 8) arg⟩

/-- The wrapper returns the verdict of the method. -/
theorem wrapperBack (f : GoFrame p H ⟨sp, D, 24⟩ g I start s.mem)
    (linked : Linked p I start (wrapper, btcdRV64SigVerifierVerify)) (pc : s.pc = wrapper + 54)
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

/-- The wrapper returns the ECDSA verdict over the BIP143 signature hash. -/
theorem wrapperRun (env : Segwit.Env p lib H (D - 24 - 176 - 432) I s.mem e fee v raw i)
    (hashed : Segwit.Hashed s.mem v)
    (code : Linked p I s.mem (wrapper, btcdRV64SigVerifierVerify))
    (texts : ∀ t ∈ segwitTexts, Linked p I s.mem t) (checks : SigCache.Checks p lib H V)
    (given : EcdsaCode p I V s.mem)
    (cache : SigCache.Allowed p V.allows I s.mem (readLE s.mem (vm + 88) 8))
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 632 ≤ D ∧ V.depth + 304 ≤ D)
    (pc : s.pc = wrapper) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (tag : (p.readable (s.regs 10) ∧ I (s.regs 10)) ∧ s.mem (s.regs 10) = 2)
    (object : WitnessObject (fun x => p.readable x ∧ I x) s.mem (s.regs 10 + 8) vm v key der)
    (parsed : key.length ≠ 32) (short : key.length ≤ 520 ∧ der.length < 520)
    (room : segwitCost H V fee ≤ H.room s.mem) :
    Served p lib (Replied H (segwitCost H V fee)
      (Secp256k1.Ecdsa.verifyEncoded false key der (SegwitHash.digest s.mem v raw i)) s) s := by
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem [] [] 0 s.mem :=
    ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (wrapperEnter code base (by omega) pc rfl rfl rfl rfl tag)
    fun t ⟨ht, t1, t10⟩ => ?_
  have inner := ht.locals.frame
  have effect := ((ht.locals.forget (List.forall_mem_nil _)).higher (k := 24)
    (a := ⟨s.regs 2, D, 0⟩) (area := []) (l := []) frame (by dsimp only; omega)).effect
  have whole : GoFrame p H ⟨t.regs 2, D - 24, 24⟩ (s.regs 27) I s.mem t.mem := by
    rw [ht.stack]
    exact inner
  have sub : ∀ x, I x → I x ∨ I x := fun _ h => .inl h
  have both : GoFrame p H ⟨t.regs 2, D - 24, 16⟩ (t.regs 27) (fun x => I x ∨ I x) t.mem t.mem := by
    rw [ht.thread]
    exact (whole.enter (d := D - 24) (top := 16) (Nat.le_refl _)
      (by decide : 16 ≤ 24)).rebase.protect
        (fun x mem => (whole.enter (d := D - 24) (top := 16) (Nat.le_refl _)
        (by decide : 16 ≤ 24)).off x mem) fun x mem => whole.safe x mem
  have digest : SegwitHash.digest t.mem v raw i = SegwitHash.digest s.mem v raw i := by
    unfold SegwitHash.digest
    rw [env.body inner]
  refine (segwitRun (D := D - 24) (I := fun x => I x ∨ I x) (vm := vm) (env.widen inner)
    (env.hashed inner hashed) (fun x mem => linkedMore (texts x mem) sub inner.same)
    checks (given.now sub inner.same)
    (by
      rw [show readLE t.mem (vm + 88) 8 = _ from
        inner.read ((object.engineSpan.field 88 8 (by decide)).mono fun _ h => h.2)]
      exact cache.now sub inner.same) both ht.locals.cached (by omega) ht.pc (by rw [t1]; decide)
    (by
      rw [t10]
      exact (object.kept fun x h => inner.same x h.2).mono fun _ h => ⟨h.1, .inl h.2⟩) parsed short
    (by have := effect.grown.room; omega)).bind fun u reply => ?_
  rw [digest] at reply
  have low := whole.held.deep
  have high := (whole.held.base whole.held.write).1
  dsimp only at low high
  have known := ht.know (0, 8, _) (.head _)
  dsimp only at known
  rw [show s.regs 2 - word 24 + word 0 = s.regs 2 - word 24 from BitVec.add_zero _,
    ← ht.stack] at known
  have cell : readLE u.mem (t.regs 2) 8 = s.regs 1 := by
    refine Eq.trans ?_ known
    refine Spend.read_same (a := t.regs 2) (size := 8) (off := 0) (count := 8)
      (fun i hi => ?_) (Nat.le_refl 8) |> fun eq => by simpa [word] using eq
    refine reply.kept _ (whole.used.area.2 i (by dsimp only; omega)) ?_
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  have step : StackArea.Step H ⟨t.regs 2, D - 24, 24⟩ (segwitCost H V fee) t.mem u.mem :=
    ⟨reply.grown, fun x safe off => reply.kept x safe
      (whole.held.off_high (off := 8) (n := 8) off (by decide : 16 ≤ 24))⟩
  refine RV64.Served.block (wrapperBack (SavedStack.GoFrame.stepped whole step) code
      (reply.back.1.trans t1) reply.back.2.1 (reply.back.2.2.trans ht.thread) cell even)
    fun y ⟨ypc, y2, y27, y10, ym⟩ => .done ⟨⟨ypc, ?_, y27⟩, by rw [y10]; exact reply.bit, ?_, ?_⟩
  · rw [y2, ht.stack]
    exact BitVec.sub_add_cancel _ _
  · have grown := effect.grown.trans reply.grown
    rwa [Nat.zero_add, ← ym] at grown
  intro x safe
  have lift := frame.held.deep
  dsimp only at lift
  have down : (t.regs 2).toNat = (s.regs 2).toNat - 24 := by
    rw [ht.stack]
    exact StackArea.below_nat (by omega)
  rw [ym, reply.kept x (by
    rw [ht.stack]
    exact frame.held.safe (safe.grown effect.grown) (by dsimp only; omega)) (by
    have := safe.high
    have := x.isLt
    have := (s.regs 2).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, down]
    simp only [BitVec.reduceToNat]
    omega)]
  exact effect.kept x safe fun _ no => by cases no

end BtcLean.Impl.ISA.RV64.WitnessVerify
