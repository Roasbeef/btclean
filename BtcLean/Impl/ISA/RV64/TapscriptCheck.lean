import BtcLean.Impl.ISA.RV64.TapscriptEntry

/-!
  # The calls of the btcd tapscript signature check on RV64

  With its table of options verifyTapscript calls the signature hash. After it
  the method copies the key and the signature from its record and calls the
  Schnorr check.

  Checked claims:
  * The method passes the fields of its Taproot record.
  * The record of the check holds the key, the signature without its hash type
    and the signature hash.
  * The method returns false without a signature hash, and otherwise the verdict
    of the check.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g r c link o w d n : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : Args} {l : Fields}
  {key sig : List UInt8} {annex : Option (List UInt8)} {sc : Word}

/-- A word of the Taproot record inside the record at `r`. -/
theorem inner_field (f : GoFrame p H ⟨sp, depth, 280⟩ g I start m) (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (off k : Nat) (fits : off + k ≤ 160) (even : k = 4 ∨ k = 8) (line : off % k = 0) :
    DataAccess p.readable (r + word (120 + off)) k ∧
      readLE m (r + word (120 + off)) k = readLE start (c + word off) k := by
  have at_ : r + word (120 + off) = c + word off := by
    rw [← base, BitVec.add_assoc]
    exact congrArg (r + ·) (BitVec.ofNat_add 120 off)
  have part := field record.span record.aligned off k fits even line
  rw [at_]
  exact ⟨part.1, f.read part.2⟩

/-- The hash type in the low half of its register. -/
private theorem low_type (v : Args) : (typeWord v).truncate 32 = v.hashType.toBitVec := by
  simp [typeWord]

/-- The method calls the signature hash with `n` options. -/
theorem scriptCall (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 262) l cost s)
    (a : s.regs 5 = r ∧ s.regs 6 = n ∧ s.regs 17 = sp + 128) (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first here l cost u ∧ u.regs 1 = script + 298 ∧
        Passes v (sp + 128) n u.regs := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f := fun off k fits even line =>
    inner_field h.locals.frame base record off k fits even line
  rv_window text ex
  simp only [a,
    show readLE s.mem (r + 208) 8 = v.hashes from
      (f 88 8 (by decide) (.inr rfl) rfl).2.trans record.hashes,
    show readLE s.mem (r + 192) 4 = typeWord v from
      (f 72 4 (by decide) (.inl rfl) rfl).2.trans record.type,
    show readLE s.mem (r + 216) 8 = v.tx from
      (f 96 8 (by decide) (.inr rfl) rfl).2.trans record.tx,
    show readLE s.mem (r + 224) 8 = v.index from
      (f 104 8 (by decide) (.inr rfl) rfl).2.trans record.index,
    show readLE s.mem (r + 256) 8 = v.prevs from
      (f 136 8 (by decide) (.inr rfl) rfl).2.trans record.prevs,
    show readLE s.mem (r + 264) 8 = v.count from
      (f 144 8 (by decide) (.inr rfl) rfl).2.trans record.count]
  exact ⟨(f 88 8 (by decide) (.inr rfl) rfl).1, (f 72 4 (by decide) (.inl rfl) rfl).1,
    (f 96 8 (by decide) (.inr rfl) rfl).1, (f 104 8 (by decide) (.inr rfl) rfl).1,
    (f 136 8 (by decide) (.inr rfl) rfl).1, (f 144 8 (by decide) (.inr rfl) rfl).1,
    (f 152 8 (by decide) (.inr rfl) rfl).1, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide,
    ⟨rfl, low_type v, rfl, rfl, rfl, rfl, a.2.2, rfl⟩⟩

/-- The words of the record of the check. The slice at offset 216 is the
signature with its hash type, which only the cache reads. -/
abbrev describing (start : Memory) (c d : Word) : Fields :=
  [(240, 8, d), (256, 8, 32), (248, 8, 32), (216, 8, readLE start (c + 24) 8),
    (232, 8, readLE start (c + 40) 8), (224, 8, readLE start (c + 32) 8),
    (192, 8, readLE start (c + 48) 8), (208, 8, readLE start (c + 64) 8),
    (200, 8, readLE start (c + 56) 8), (168, 8, readLE start c 8),
    (184, 8, readLE start (c + 16) 8), (176, 8, readLE start (c + 8) 8), (160, 1, 1)]

/-- The words of the record after its first slice. -/
abbrev keyed (start : Memory) (c : Word) : Fields :=
  [(168, 8, readLE start c 8), (184, 8, readLE start (c + 16) 8),
    (176, 8, readLE start (c + 8) 8), (160, 1, 1)]

/-- The method starts the record of the check with the public key. -/
theorem scriptKey (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 298) (holding link r) cost s)
    (error : s.regs 13 = 0) (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first (script + 398) (keyed start c ++ holding link r) cost
        u ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = s.regs 11 ∧ u.regs 12 = s.regs 12 ∧
        u.regs 5 = sp + 160 ∧ u.regs 6 = r := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_window text ex
  simp only [error]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack]
  refine put seat code 160 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 168 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 176 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 184 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 192 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 200 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 208 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 216 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 224 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 232 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 240 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 248 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 256 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put (x := 1) (seat.forget fun _ => .tail _) code 160 1 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have zero : readLE start (c + word 0) 8 = readLE start c 8 :=
    congrArg (readLE start · 8) (BitVec.add_zero _)
  have f := fun off fits line => inner_field seat.frame base record off 8 fits (.inr rfl) line
  rv_window text ex
  simp only [h.stack, show readLE m0 (sp + 272) 8 = r from
    seat.holds (272, 8, r) (by field_mem),
    show readLE m0 (r + 120) 8 = _ from (f 0 (by decide) rfl).2.trans zero,
    show readLE m0 (r + 128) 8 = readLE start (c + 8) 8 from (f 8 (by decide) rfl).2,
    show readLE m0 (r + 136) 8 = readLE start (c + 16) 8 from (f 16 (by decide) rfl).2]
  refine ⟨h.get (by decide), (f 0 (by decide) rfl).1, (f 8 (by decide) rfl).1,
    (f 16 (by decide) rfl).1, put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The method describes the check in its frame and passes the signature cache
of the verifier. -/
theorem scriptRecord (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 398) (keyed start c ++ holding link r)
      cost s)
    (a : s.regs 10 = d ∧ s.regs 11 = 32 ∧ s.regs 12 = 32 ∧ s.regs 5 = sp + 160 ∧ s.regs 6 = r)
    (base : r + 120 = c)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc) :
    CheckedArrives p s fun u =>
      InScript p H sp g depth I start first btcdRV64CheckSignatureBase
        (describing start c d ++ holding link r) cost u ∧ u.regs 1 = script + 450 ∧
        u.regs 10 = sc ∧ u.regs 11 = sp + word 160 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have f {m : Memory} (seat : GoFrame p H ⟨sp, depth, 280⟩ g I start m) := fun off fits line =>
    inner_field seat base record off 8 fits (.inr rfl) line
  rv_window text ex
  simp only [h.stack, a,
    show readLE s.mem (r + 168) 8 = readLE start (c + 48) 8 from
      (f seat.frame 48 (by decide) rfl).2,
    show readLE s.mem (r + 176) 8 = readLE start (c + 56) 8 from
      (f seat.frame 56 (by decide) rfl).2,
    show readLE s.mem (r + 184) 8 = readLE start (c + 64) 8 from
      (f seat.frame 64 (by decide) rfl).2]
  refine ⟨(f seat.frame 48 (by decide) rfl).1, (f seat.frame 56 (by decide) rfl).1,
    (f seat.frame 64 (by decide) rfl).1, put seat code 200 8 (of_decide_eq_true rfl)
      (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 192 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, a,
    show readLE m1 (r + 144) 8 = readLE start (c + 24) 8 from
      (f seat.frame 24 (by decide) rfl).2,
    show readLE m1 (r + 152) 8 = readLE start (c + 32) 8 from
      (f seat.frame 32 (by decide) rfl).2,
    show readLE m1 (r + 160) 8 = readLE start (c + 40) 8 from
      (f seat.frame 40 (by decide) rfl).2]
  refine ⟨(f seat.frame 24 (by decide) rfl).1, (f seat.frame 32 (by decide) rfl).1,
    (f seat.frame 40 (by decide) rfl).1, put seat code 224 8 (of_decide_eq_true rfl)
      (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine put seat code 232 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack, a]
  refine put seat code 248 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack, a]
  refine put seat code 256 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun _ seat text => ?_
  rv_window text ex
  simp only [h.stack, a]
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [a, show readLE m3 (r + 200) 8 = sc from
    (f seat.frame 80 (by decide) rfl).2.trans record.cache]
  exact ⟨(f seat.frame 80 (by decide) rfl).1, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide, rfl, rfl⟩

/-- Without a signature hash the method returns false. -/
theorem scriptFail (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 298) l cost s) (error : s.regs 13 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 264 ∧ t.regs 27 = g ∧
      t.regs 10 = 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_right (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- The method returns the verdict of checkSignature. -/
theorem scriptLeave (code : Linked p I start scriptText)
    (h : InScript p H sp g depth I start first (script + 450) l cost s)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 264 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
