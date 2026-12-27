import BtcLean.Impl.ISA.RV64.TaprootVerifyEntry

/-!
  # The Verify method of the btcd Taproot verifier on RV64 after its hash

  If the signature hash has an error, the method returns false. Otherwise it
  describes the check in a record in its frame and calls checkSignature.

  Checked claims:
  * The record holds the slices of the verifier and of the signature hash.
  * The method restores the platform registers.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g b c link d : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : Args}
  {l : Fields} {key sig : List UInt8} {annex : Option (List UInt8)} {sc : Word}

/-- The words of the record of the check. -/
abbrev checking (start : Memory) (c d : Word) : Fields :=
  [(224, 8, d), (240, 8, 32), (232, 8, 32), (200, 8, readLE start (c + 24) 8),
    (216, 8, readLE start (c + 40) 8), (208, 8, readLE start (c + 32) 8),
    (176, 8, readLE start (c + 48) 8), (192, 8, readLE start (c + 64) 8),
    (184, 8, readLE start (c + 56) 8), (152, 8, readLE start c 8),
    (168, 8, readLE start (c + 16) 8), (160, 8, readLE start (c + 8) 8), (144, 1, 1)]

/-- The method describes the check in its frame and passes the signature cache
of the verifier. -/
theorem methodRecord (run : InMethod p H sp g depth I start first (method + 200) (kept link c)
      cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify))
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 13 = 0)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start first btcdRV64CheckSignatureBase
        (checking start c d ++ kept link c) cost u ∧
        u.regs 1 = method + 352 ∧ u.regs 10 = sc ∧ u.regs 11 = sp + 144 := by
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  have seat := run.locals
  dsimp only at text ex
  have f (off : Nat) (fits : off + 8 ≤ 160) (at_ : off % 8 = 0) :=
    field record.span record.aligned off 8 fits (.inr rfl) at_
  have r {m : Memory} (seat : GoFrame p H ⟨sp, depth, 264⟩ g I start m) (off : Nat)
      (fits : off + 8 ≤ 160) (at_ : off % 8 = 0) :
      readLE m (c + word off) 8 = readLE start (c + word off) 8 := seat.read (f off fits at_).2
  have get0 : DataAccess p.readable c 8 := by
    have got := (f 0 (by decide) rfl).1
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  have first0 {m : Memory} (seat : GoFrame p H ⟨sp, depth, 264⟩ g I start m) :
      readLE m c 8 = readLE start c 8 := by
    have got := r seat 0 (by decide) rfl
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  rv_window text ex
  simp only [a]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [run.stack]
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 152 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 160 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 168 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 176 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 184 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 192 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 200 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 208 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 216 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m9 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 224 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m10 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 232 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m11 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 240 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m12 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put (x := 1) (seat.forget fun _ => .tail _) code 144 1 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => by simp [readLE, storeLE]) fun m13 seat text => ?_
  have r0 : readLE m13 c 8 = _ := first0 seat.frame
  have r8 : readLE m13 (c + 8) 8 = _ := r seat.frame 8 (by decide) rfl
  have r16 : readLE m13 (c + 16) 8 = _ := r seat.frame 16 (by decide) rfl
  rv_window text ex
  simp only [run.stack, show readLE m13 (sp + 256) 8 = c from
    seat.holds (256, 8, c) (by field_mem), r0, r8, r16]
  refine ⟨run.get (by decide), get0, (f 8 (by decide) rfl).1, (f 16 (by decide) rfl).1,
    put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m14 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m15 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m16 seat text => ?_
  have r48 : readLE m16 (c + 48) 8 = _ := r seat.frame 48 (by decide) rfl
  have r56 : readLE m16 (c + 56) 8 = _ := r seat.frame 56 (by decide) rfl
  have r64 : readLE m16 (c + 64) 8 = _ := r seat.frame 64 (by decide) rfl
  rv_window text ex
  simp only [run.stack, r48, r56, r64]
  refine ⟨(f 48 (by decide) rfl).1, (f 56 (by decide) rfl).1, (f 64 (by decide) rfl).1,
    put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m17 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 192 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m18 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m19 seat text => ?_
  have r24 : readLE m19 (c + 24) 8 = _ := r seat.frame 24 (by decide) rfl
  have r32 : readLE m19 (c + 32) 8 = _ := r seat.frame 32 (by decide) rfl
  have r40 : readLE m19 (c + 40) 8 = _ := r seat.frame 40 (by decide) rfl
  rv_window text ex
  simp only [run.stack, r24, r32, r40]
  refine ⟨(f 24 (by decide) rfl).1, (f 32 (by decide) rfl).1, (f 40 (by decide) rfl).1,
    put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m20 seat text => ?_⟩
  rv_window text ex
  simp only [run.stack]
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m21 seat text => ?_
  rv_window text ex
  simp only [run.stack]
  refine put seat code 200 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m22 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 232 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m23 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m24 seat text => ?_
  rv_window text ex
  simp only [run.stack, a]
  refine put seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m25 seat text => ?_
  have cache : readLE m25 (c + 80) 8 = sc := (r seat.frame 80 (by decide) rfl).trans record.cache
  rv_window text ex
  simp only [cache]
  exact ⟨(f 80 (by decide) rfl).1, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The return address in the frame. -/
private theorem linkGet (h : InMethod p H sp g depth I start first b l cost s)
    (at_ : (0, 8, link) ∈ l) :
    DataAccess p.readable sp 8 ∧ readLE s.mem sp 8 = link := by
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have known := h.know (0, 8, _) at_
  have got := h.get (q := word 0) (k := 8) (by decide)
  dsimp only at known
  rw [zero] at known got
  exact ⟨got, known⟩

/-- Without a signature hash the method returns false. -/
theorem methodFail (h : InMethod p H sp g depth I start first (method + 200) l cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify))
    (error : s.regs 13 ≠ 0) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 248 ∧ t.regs 27 = g ∧
      t.regs 10 = 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := linkGet h at_
  rv_window text ex
  rw [ite_eq_right (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- The method returns the verdict of checkSignature. -/
theorem methodLeave (h : InMethod p H sp g depth I start first (method + 352) l cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify))
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 248 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := linkGet h at_
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
