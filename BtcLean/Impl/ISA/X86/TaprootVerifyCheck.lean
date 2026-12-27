import BtcLean.Impl.ISA.X86.TaprootVerifyEntry

/-!
  # The Verify method of the btcd Taproot verifier on x86-64 after its hash

  If the signature hash has an error, the method returns false. Otherwise it
  describes the check in a record in its frame and calls checkSignature.

  Checked claims:
  * The record holds the slices of the verifier and of the signature hash, and
    CheckSignature gets the signature cache of the verifier.
  * The method restores the platform registers.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g c link d : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : Args}
  {l : Fields} {key sig : List UInt8} {annex : Option (List UInt8)} {sc : Word}

/-- The words of the record of the check. -/
abbrev checking (start : Memory) (c d : Word) : Fields :=
  [(216, 8, d), (232, 8, 32), (224, 8, 32), (192, 8, readLE start (c + 24) 8),
    (208, 8, readLE start (c + 40) 8), (200, 8, readLE start (c + 32) 8),
    (168, 8, readLE start (c + 48) 8), (184, 8, readLE start (c + 64) 8),
    (176, 8, readLE start (c + 56) 8), (144, 8, readLE start c 8),
    (160, 8, readLE start (c + 16) 8), (152, 8, readLE start (c + 8) 8), (136, 1, 1)]

/-- The method describes the check in its frame and passes the signature cache
of the verifier. -/
theorem methodRecord (user : Canonical p)
    (h : InMethod p H sp g depth I start first (Runs (method + 261) sp g) (kept link c) cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify)) (deep : 8 ≤ depth)
    (a : s.regs 0 = d ∧ s.regs 3 = 32 ∧ s.regs 1 = 32 ∧ s.regs 7 = 0)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start first (Calls btcdAMD64CheckSignatureBase (method + 479) sp g)
        (checking start c d ++ kept link c) cost u ∧ u.regs 0 = sc ∧ u.regs 3 = sp + 136 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have f (off : Nat) (fits : off + 8 ≤ 160) := (field user record.span off 8 fits).1
  have r {m : Memory} (seat : GoFrame p H ⟨sp, depth, 264⟩ g I start m) (off : Nat)
      (fits : off + 8 ≤ 160) : readLE m (c + word off) 8 = readLE start (c + word off) 8 :=
    seat.read (field user record.span off 8 fits).2
  have get0 : UserSpan p.readable c 8 := by
    have got := f 0 (by decide)
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  have first0 {m : Memory} (seat : GoFrame p H ⟨sp, depth, 264⟩ g I start m) :
      readLE m c 8 = readLE start c 8 := by
    have got := r seat 0 (by decide)
    rwa [show c + word 0 = c from BitVec.add_zero _] at got
  x86_block text
  simp only [a]
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine putPair user seat code 136 (of_decide_eq_true rfl) (by decide) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 152 (of_decide_eq_true rfl) (by decide) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 168 (of_decide_eq_true rfl) (by decide) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 184 (of_decide_eq_true rfl) (by decide) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 200 (of_decide_eq_true rfl) (by decide) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 216 (of_decide_eq_true rfl) (by decide) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 224 (of_decide_eq_true rfl) (by decide) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 1) user seat code 136 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m7 seat text => ?_
  have r0 : readLE m7 c 8 = _ := first0 seat.frame
  have r8 : readLE m7 (c + 8) 8 = _ := r seat.frame 8 (by decide)
  have r16 : readLE m7 (c + 16) 8 = _ := r seat.frame 16 (by decide)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, show readLE m7 (sp + 256) 8 = c from
    seat.holds (256, 8, c) (by field_mem), r0, r8, r16]
  refine ⟨h.get user (by decide), get0, f 8 (by decide), f 16 (by decide),
    put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m9 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 144 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m10 seat text => ?_
  have r48 : readLE m10 (c + 48) 8 = _ := r seat.frame 48 (by decide)
  have r56 : readLE m10 (c + 56) 8 = _ := r seat.frame 56 (by decide)
  have r64 : readLE m10 (c + 64) 8 = _ := r seat.frame 64 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack, r48, r56, r64]
  refine ⟨f 48 (by decide), f 56 (by decide), f 64 (by decide),
    put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m11 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m12 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m13 seat text => ?_
  have r24 : readLE m13 (c + 24) 8 = _ := r seat.frame 24 (by decide)
  have r32 : readLE m13 (c + 32) 8 = _ := r seat.frame 32 (by decide)
  have r40 : readLE m13 (c + 40) 8 = _ := r seat.frame 40 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack, r24, r32, r40]
  refine ⟨f 24 (by decide), f 32 (by decide), f 40 (by decide),
    put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m14 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m15 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 192 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m16 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m17 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 232 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m18 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m19 seat text => ?_
  have cache : readLE m19 (c + 80) 8 = sc := (r seat.frame 80 (by decide)).trans record.cache
  x86_block text
  simp only [zeroAdd, run.stack, cache]
  exact ⟨f 80 (by decide), below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m19) (enters% run) (by decide), by exact seat.called deep⟩, rfl, rfl⟩

/-- Without a signature hash the method returns false. -/
theorem methodFail (user : Canonical p)
    (h : InMethod p H sp g depth I start first (Runs (method + 261) sp g) l cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify))
    (error : s.regs 7 ≠ 0) (at_ : (248, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 256) g t ∧ t.regs 0 = 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 248) 8 = link := h.know (248, 8, _) at_
  x86_block text
  rw [ite_eq_right (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 240) (by decide), h.get user (q := 248) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- The method returns the verdict of checkSignature. -/
theorem methodLeave (user : Canonical p)
    (h : InMethod p H sp g depth I start first (Runs (method + 479) sp g) l cost s)
    (code : Linked p I start (method, btcdAMD64TaprootSigVerifierVerify))
    (at_ : (248, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 256) g t ∧ t.regs 0 = s.regs 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 248) 8 = link := h.know (248, 8, _) at_
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 240) (by decide), h.get user (q := 248) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Taproot
