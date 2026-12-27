import BtcLean.Impl.ISA.SchnorrAsk
import BtcLean.Impl.ISA.X86.TapscriptEntry

/-!
  # The btcd tapscript signature check on x86-64 after its options

  verifyTapscript passes the arguments of its record and the table of options to
  the signature hash. If the hash has an error, the method returns false.
  Otherwise it describes the check in a record in its frame and calls
  checkSignature.

  Checked claims:
  * The call of the signature hash gets the fields of the verifier.
  * The record holds the slices of the verifier and of the signature hash.
  * checkSignature gets the signature cache of the verifier as its first argument.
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

variable {p : Permissions} {H : GoHeap} {sp g r c link o w d n : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : Args} {l : Fields}
  {key sig : List UInt8} {annex : Option (List UInt8)} {sc : Word}

/-- A word of the Taproot record inside the record at `r`. -/
theorem inner_field (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 280⟩ g I start m)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (off k : Nat) (fits : off + k ≤ 160) :
    UserSpan p.readable (r + word (120 + off)) k ∧
      readLE m (r + word (120 + off)) k = readLE start (c + word off) k := by
  have at_ : r + word (120 + off) = c + word off := by
    rw [← base, BitVec.add_assoc]
    exact congrArg (r + ·) (BitVec.ofNat_add 120 off)
  have part := field user record.span off k fits
  rw [at_]
  exact ⟨part.1, f.read part.2⟩

/-- The hash type in the low half of its register. -/
private theorem half_type (v : Args) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (typeWord v))).truncate 32 = v.hashType.toBitVec := by
  rw [typeWord]
  bv_decide

/-- The frame while the table of options is in use. -/
abbrev tabled (link r o w : Word) : Fields := (128, 8, w) :: (120, 8, o) :: scriptHolding link r

/-- The method calls the signature hash with `n` options. -/
theorem scriptCall (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 316) sp g) (tabled link r o w)
      cost s) (deep : 8 ≤ depth) (a : s.regs 10 = r ∧ s.regs 0 = n ∧ s.regs 2 = sp + 120)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (Calls here (script + 391) sp g)
        ((8, 8, n) :: (0, 8, sp + 120) :: tabled link r o w) cost u ∧ Passes v u.regs := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f := fun off k fits => inner_field user h.locals.frame base record off k fits
  x86_block text
  simp only [zeroAdd, run.stack, a,
    show readLE s.mem (r + 208) 8 = v.hashes from (f 88 8 (by decide)).2.trans record.hashes,
    show readLE s.mem (r + 192) 4 = typeWord v from (f 72 4 (by decide)).2.trans record.type,
    show readLE s.mem (r + 216) 8 = v.tx from (f 96 8 (by decide)).2.trans record.tx,
    show readLE s.mem (r + 224) 8 = v.index from (f 104 8 (by decide)).2.trans record.index,
    show readLE s.mem (r + 256) 8 = v.prevs from (f 136 8 (by decide)).2.trans record.prevs,
    show readLE s.mem (r + 264) 8 = v.count from (f 144 8 (by decide)).2.trans record.count]
  refine ⟨(f 88 8 (by decide)).1, (f 72 4 (by decide)).1, (f 96 8 (by decide)).1,
    (f 104 8 (by decide)).1, (f 136 8 (by decide)).1, (f 144 8 (by decide)).1,
    (f 152 8 (by decide)).1, put user h.locals code 0 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 8 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [run.stack]
  have seat := seat.forget (l' := (8, 8, n) :: (0, 8, sp + 120) :: tabled link r o w)
    fun _ => .tail _
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m3) (enters% run) (by decide), by exact seat.called deep⟩,
    ⟨rfl, half_type v, rfl, rfl, rfl, rfl⟩⟩

/-- The words of the record of the check. The slice at offset 208 is the
signature with its hash type, which only the cache reads. -/
abbrev describing (start : Memory) (c d : Word) : Fields :=
  [(232, 8, d), (248, 8, 32), (240, 8, 32), (208, 8, readLE start (c + 24) 8),
    (224, 8, readLE start (c + 40) 8), (216, 8, readLE start (c + 32) 8),
    (184, 8, readLE start (c + 48) 8), (200, 8, readLE start (c + 64) 8),
    (192, 8, readLE start (c + 56) 8), (160, 8, readLE start c 8),
    (176, 8, readLE start (c + 16) 8), (168, 8, readLE start (c + 8) 8), (152, 1, 1)]

/-- The words of the record after its first slice. -/
abbrev keyed (start : Memory) (c : Word) : Fields :=
  [(160, 8, readLE start c 8), (176, 8, readLE start (c + 16) 8),
    (168, 8, readLE start (c + 8) 8), (152, 1, 1)]

/-- The method starts the record of the check with the public key. -/
theorem scriptKey (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 391) sp g)
      (scriptHolding link r) cost s)
    (error : s.regs 7 = 0)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (Runs (script + 508) sp g)
        (keyed start c ++ scriptHolding link r) cost u ∧
        u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
        u.regs 2 = sp + word 152 ∧ u.regs 6 = r := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  x86_block text
  simp only [error]
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine putPair user seat code 152 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 168 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 184 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 200 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 216 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 232 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 240 (of_decide_eq_true rfl) (by decide) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := 1) user seat code 152 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have zero : readLE start (c + word 0) 8 = readLE start c 8 :=
    congrArg (readLE start · 8) (BitVec.add_zero _)
  have f := fun off k fits => inner_field user seat.frame base record off k fits
  x86_block text
  simp only [zeroAdd, run.stack, show readLE m0 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem),
    show readLE m0 (r + 120) 8 = _ from (f 0 8 (by decide)).2.trans zero,
    show readLE m0 (r + 128) 8 = readLE start (c + 8) 8 from
      (f 8 8 (by decide)).2,
    show readLE m0 (r + 136) 8 = readLE start (c + 16) 8 from
      (f 16 8 (by decide)).2]
  refine ⟨h.get user (by decide), (f 0 8 (by decide)).1, (f 8 8 (by decide)).1,
    (f 16 8 (by decide)).1, put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, rfl, rfl, rfl, rfl,
      rfl⟩

/-- The method describes the check in its frame. -/
theorem scriptRecord (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 508) sp g)
      (keyed start c ++ scriptHolding link r) cost s)
    (deep : 8 ≤ depth) (a : s.regs 0 = d ∧ s.regs 3 = 32 ∧ s.regs 1 = 32 ∧
      s.regs 2 = sp + word 152 ∧ s.regs 6 = r)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (Calls btcdAMD64CheckSignatureBase (script + 637) sp g)
        (describing start c d ++ scriptHolding link r) cost u ∧ u.regs 0 = sc ∧
        u.regs 3 = sp + word 152 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have f := fun off k fits => inner_field user seat.frame base record off k fits
  x86_block text
  simp only [zeroAdd, run.stack, a,
    show readLE s.mem (r + 168) 8 = readLE start (c + 48) 8 from
      (f 48 8 (by decide)).2,
    show readLE s.mem (r + 176) 8 = readLE start (c + 56) 8 from
      (f 56 8 (by decide)).2,
    show readLE s.mem (r + 184) 8 = readLE start (c + 64) 8 from
      (f 64 8 (by decide)).2]
  refine ⟨(f 48 8 (by decide)).1, (f 56 8 (by decide)).1, (f 64 8 (by decide)).1,
    put user seat code 192 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have f := fun off k fits => inner_field user seat.frame base record off k fits
  x86_block text
  simp only [zeroAdd, run.stack, a,
    show readLE m2 (r + 144) 8 = readLE start (c + 24) 8 from
      (f 24 8 (by decide)).2,
    show readLE m2 (r + 152) 8 = readLE start (c + 32) 8 from
      (f 32 8 (by decide)).2,
    show readLE m2 (r + 160) 8 = readLE start (c + 40) 8 from
      (f 40 8 (by decide)).2]
  refine ⟨(f 24 8 (by decide)).1, (f 32 8 (by decide)).1, (f 40 8 (by decide)).1,
    put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 240 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 248 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a]
  refine put user seat code 232 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  have f := fun off k fits => inner_field user seat.frame base record off k fits
  x86_block text
  simp only [zeroAdd, run.stack, a,
    show readLE m4 (r + 200) 8 = sc from (f 80 8 (by decide)).2.trans record.cache]
  exact ⟨(f 80 8 (by decide)).1, below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m4) (enters% run) (by decide), by exact seat.called deep⟩, rfl, rfl⟩

/-- Without a signature hash the method returns false. -/
theorem scriptFail (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 391) sp g) l cost s)
    (error : s.regs 7 ≠ 0) (at_ : (264, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 272) g t ∧ t.regs 0 = 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 264) 8 = link := h.know (264, 8, _) at_
  x86_block text
  rw [ite_eq_right (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 256) (by decide), h.get user (q := 264) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- The method returns the verdict of checkSignature. -/
theorem scriptLeave (user : Canonical p) (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (Runs (script + 637) sp g) l cost s)
    (at_ : (264, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 272) g t ∧ t.regs 0 = s.regs 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 264) 8 = link := h.know (264, 8, _) at_
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 256) (by decide), h.get user (q := 264) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Taproot
