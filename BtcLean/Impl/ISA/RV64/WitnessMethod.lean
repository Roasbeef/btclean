import BtcLean.Impl.ISA.RV64.SegwitHash
import BtcLean.Impl.ISA.RV64.WitnessObject
import BtcLean.Impl.ISA.RV64.WitnessSigCheck

/-!
  # The blocks of the segwit method Verify in btcd on RV64

  The method computes the BIP143 signature hash with the hashes that the
  caller cached. Then it describes the ECDSA check in a record in its frame
  and calls checkSignature.

  Checked claims:
  * The first block passes the arguments of the signature hash.
  * The second block stores the record for the key, the signature and the
    digest.
  * The last block returns the verdict of checkSignature.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put field)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of the method. -/
abbrev segwitMethod : Word := btcdRV64VerifySegwitV0Base

/-- The parts of the stack that the method may change. -/
def segwitArea : List (Nat × Nat) := [(0, 176), (184, 8)]

/-- The words that the method saves at its entry. -/
abbrev segwitSaved (link c : Word) : Fields := [(184, 8, c), (0, 8, link)]

/-- The state of the method at one program counter. -/
abbrev InSegwit := ReadyIn 192 segwitArea

variable {p : Permissions} {H : GoHeap} {S sp g c vm link d : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {v : Segwit.Args} {l : Fields}
  {key der : List UInt8}

/-- The method passes the arguments of the signature hash. -/
theorem segwitEnter (code : Linked p I start (segwitMethod, btcdRV64VerifySegwitV0))
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start start [(8, 8)] [] 0 s.mem)
    (deep : 256 ≤ D) (pc : s.pc = segwitMethod) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = c)
    (object : WitnessObject (fun x => p.readable x ∧ I x) start c vm v key der) :
    CheckedArrives p s fun u =>
      InSegwit p H (S - word 176) g (D - 176) I start start SegwitHash.here (segwitSaved link c)
        0 u ∧ u.regs 1 = segwitMethod + 106 ∧ SegwitHash.Passes v u.regs := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 176, D - 176, 192⟩ g I start start segwitArea []
      0 s.mem := h.deeper (k := 176) (by dsimp only; omega) rfl
  have base : S + -176 = S - word 176 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -48).toNat = S.toNat - 48 := by
    rw [show S + -48 = S - word 48 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 176, D - 176, 192⟩ g I start start segwitArea [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 176, D - 176, 192⟩ g I start start segwitArea
        [(0, 8, w)] 0 q → Text.Mapped segwitMethod btcdRV64VerifySegwitV0 q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 176) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 176) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 176 + word 0 = S - word 176 from BitVec.add_zero _] at done
  have f (off k : Nat) (fits : off + k ≤ 112) (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :=
    field object.span object.aligned.1 off k fits even at_
  have e (off : Nat) (fits : off + 8 ≤ 440) (at_ : off % 8 = 0) :=
    field object.engineSpan object.aligned.2 off 8 fits (.inr rfl) at_
  have get0 : DataAccess p.readable c 8 ∧ Span I c 8 := by
    have got := f 0 8 (by decide) (.inr rfl) rfl
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt seat fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
  rv_window text ex
  simp only [arg]
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have r0 : readLE m2 c 8 = vm := (seat.frame.read get0.2).trans object.engine
  have rh : readLE m2 (vm + 96) 8 = v.hashes :=
    (seat.frame.read (e 96 (by decide) rfl).2).trans object.hashes.1
  rv_window text ex
  simp only [arg, r0, rh]
  refine ⟨get0.1, (e 96 (by decide) rfl).1, ?_⟩
  rw [ite_eq_left (by simpa using object.hashes.2)]
  have r80 : readLE m2 (c + 80) 8 = v.script :=
    (seat.frame.read (f 80 8 (by decide) (.inr rfl) rfl).2).trans object.script.1
  have r88 : readLE m2 (c + 88) 8 = v.size :=
    (seat.frame.read (f 88 8 (by decide) (.inr rfl) rfl).2).trans object.script.2.1
  have r96 : readLE m2 (c + 96) 8 = v.cap :=
    (seat.frame.read (f 96 8 (by decide) (.inr rfl) rfl).2).trans object.script.2.2
  have r104 : readLE m2 (c + 104) 4 = _ :=
    (seat.frame.read (f 104 4 (by decide) (.inl rfl) rfl).2).trans object.type
  have e72 : readLE m2 (vm + 72) 8 = v.index :=
    (seat.frame.read (e 72 (by decide) rfl).2).trans object.index
  have e416 : readLE m2 (vm + 416) 8 = v.amount :=
    (seat.frame.read (e 416 (by decide) rfl).2).trans object.amount
  rv_window text ex
  simp only [arg, r0, r80, r88, r96, r104, e72, e416]
  exact ⟨(f 80 8 (by decide) (.inr rfl) rfl).1, (f 88 8 (by decide) (.inr rfl) rfl).1,
    (f 96 8 (by decide) (.inr rfl) rfl).1, (f 104 4 (by decide) (.inl rfl) rfl).1, get0.1,
    (e 72 (by decide) rfl).1, (e 416 (by decide) rfl).1, _, .refl,
    ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    rfl, rfl, rfl, rfl, rfl, object.tx.symm, rfl, rfl⟩

/-- The words of the record of the check. -/
abbrev checked (start : Memory) (c d : Word) : Fields :=
  [(152, 8, d), (168, 8, 32), (160, 8, 32), (128, 8, readLE start (c + 32) 8),
    (144, 8, readLE start (c + 48) 8), (136, 8, readLE start (c + 40) 8),
    (104, 8, readLE start (c + 32) 8), (120, 8, readLE start (c + 48) 8),
    (112, 8, readLE start (c + 40) 8), (80, 8, readLE start (c + 56) 8),
    (96, 8, readLE start (c + 72) 8), (88, 8, readLE start (c + 64) 8), (72, 8, 0)]

/-- The method describes the check in its frame. -/
theorem segwitRecord (run : InSegwit p H sp g depth I start first (segwitMethod + 106)
      (segwitSaved link c) cost s)
    (code : Linked p I start (segwitMethod, btcdRV64VerifySegwitV0))
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (object : WitnessObject (fun x => p.readable x ∧ I x) start c vm v key der) :
    CheckedArrives p s fun u =>
      InSegwit p H sp g depth I start first btcdRV64CheckSignatureBase
        (checked start c d ++ segwitSaved link c) cost u ∧
        u.regs 1 = segwitMethod + 254 ∧ u.regs 10 = readLE start (vm + 88) 8 ∧
        u.regs 11 = sp + 72 := by
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  have seat := run.locals
  dsimp only at text ex
  have f (off : Nat) (fits : off + 8 ≤ 112) (at_ : off % 8 = 0) :=
    field object.span object.aligned.1 off 8 fits (.inr rfl) at_
  have r {m : Memory} (seat : GoFrame p H ⟨sp, depth, 192⟩ g I start m) (off : Nat)
      (fits : off + 8 ≤ 112) (at_ : off % 8 = 0) :
      readLE m (c + word off) 8 = readLE start (c + word off) 8 := seat.read (f off fits at_).2
  have get0 : DataAccess p.readable c 8 ∧ Span I c 8 := by
    have got := f 0 (by decide) rfl
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  have e := field object.engineSpan object.aligned.2 88 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [a]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [run.stack]
  refine put seat code 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  refine put seat code 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 88 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 96 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 104 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 112 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 120 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 128 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 136 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 144 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m9 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 152 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m10 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 160 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m11 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 168 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m12 seat text => ?_
  replace seat := seat.forget fun _ => .tail _
  have r56 : readLE m12 (c + 56) 8 = _ := r seat.frame 56 (by decide) rfl
  have r64 : readLE m12 (c + 64) 8 = _ := r seat.frame 64 (by decide) rfl
  have r72 : readLE m12 (c + 72) 8 = _ := r seat.frame 72 (by decide) rfl
  rv_window text ex
  simp only [run.stack, show readLE m12 (sp + 184) 8 = c from
    seat.holds (184, 8, c) (by field_mem), r56, r64, r72]
  refine ⟨run.get (by decide), (f 56 (by decide) rfl).1, (f 64 (by decide) rfl).1,
    (f 72 (by decide) rfl).1,
    put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m13 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m14 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m15 seat text => ?_
  have r32 : readLE m15 (c + 32) 8 = _ := r seat.frame 32 (by decide) rfl
  have r40 : readLE m15 (c + 40) 8 = _ := r seat.frame 40 (by decide) rfl
  have r48 : readLE m15 (c + 48) 8 = _ := r seat.frame 48 (by decide) rfl
  rv_window text ex
  simp only [run.stack, r32, r40, r48]
  refine ⟨(f 32 (by decide) rfl).1, (f 40 (by decide) rfl).1, (f 48 (by decide) rfl).1,
    put seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m16 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m17 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m18 seat text => ?_
  have r32 : readLE m18 (c + 32) 8 = _ := r seat.frame 32 (by decide) rfl
  have r40 : readLE m18 (c + 40) 8 = _ := r seat.frame 40 (by decide) rfl
  have r48 : readLE m18 (c + 48) 8 = _ := r seat.frame 48 (by decide) rfl
  rv_window text ex
  simp only [run.stack, r32, r40, r48]
  refine ⟨(f 32 (by decide) rfl).1, (f 40 (by decide) rfl).1, (f 48 (by decide) rfl).1,
    put seat code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m19 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m20 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 128 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m21 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m22 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m23 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m24 seat text => ?_
  have r0 : readLE m24 c 8 = vm := (seat.frame.read get0.2).trans object.engine
  have cache : readLE m24 (vm + 88) 8 = readLE start (vm + 88) 8 := seat.frame.read e.2
  rv_window text ex
  simp only [r0, cache]
  exact ⟨get0.1, e.1, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The method returns the verdict of checkSignature. -/
theorem segwitBack (f : GoFrame p H ⟨sp, D, 192⟩ g I start s.mem)
    (linked : Linked p I start (segwitMethod, btcdRV64VerifySegwitV0))
    (pc : s.pc = segwitMethod + 254)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = g) (cell : readLE s.mem sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 176 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc pc ?_
  have text := linked.now f
  have ex := linked.1
  dsimp only at text ex
  have get := f.load (off := 0) (by dsimp only; omega) rfl
  rw [show (⟨sp, D, 192⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _] at get
  rv_window text ex
  simp only [stack, cell]
  exact ⟨get, even, trivial, thread, trivial⟩

end BtcLean.Impl.ISA.RV64.WitnessVerify
