import BtcLean.Impl.ISA.X86.EvalPubKeyLaxContents

/-!
  # Both measured INTEGER fields or a checked syntax failure

  The x86 decision consumes the original signature through both
  readers without assuming its syntax or the lengths of its fields.

  Checked claims:
  * The parse at +83 reaches the actual scalar offsets at +271
    or a zero result at +416, in agreement with the independent parser.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

open BtcLean.Secp256k1

/-- Reading the full header sequence gives either the measured field
locations or a checked zero result at the parser epilogue. -/
theorem laxHeaders (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word body.length) (read : UserSpan p.readable data body.length)
    (field : FieldAt m data body) (bound : body.length ≤ 520) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LaxDecision base data r m body.length
        (laxContents body) t) := by
  have suffix : LaxSuffix m data body.length 0 body :=
    ⟨bound, by simp, by simpa [word] using field⟩
  obtain ⟨ok, i, head, mem, thread, seq⟩ :=
    laxSequence (f := f) (fs := fs) code ex src len read suffix
  unfold laxContents
  cases eq : sequenceBytes body with
  | none =>
    rw [eq] at seq
    exact ⟨ok, i, head, mem, thread, seq⟩
  | some rest =>
    rw [eq] at seq
    obtain ⟨pc, kept, n, pos, start, tail⟩ := seq
    obtain ⟨_, j, step, m2, g2, first⟩ := laxInteger (f := i.flags) (fs := fs) (first := true)
      code ex (kept.2.1.trans src) n read start tail
    change CheckedTrace p ⟨base + 131, i.regs, i.flags, m, fs⟩ j at step
    rw [← pc, ← mem, ← thread] at step
    have trace := head.trans step
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    cases h : Der.readInteger rest with
    | none =>
      rw [h] at first
      exact ⟨ok, j, trace, m2, g2, LaxFailure.before first kept⟩
    | some pair =>
      obtain ⟨a, after⟩ := pair
      rw [h] at first
      obtain ⟨x, placed, bytes, remain⟩ := first
      obtain ⟨loc, held, off, nx, ready, _⟩ := placed
      obtain ⟨count, next⟩ := ready rfl
      have saved := kept.trans held
      obtain ⟨_, t, last, same, fs', second⟩ := laxInteger (f := j.flags) (fs := fs)
        (first := false) code ex (saved.2.1.trans src) (count.trans n) read next remain
      change CheckedTrace p ⟨base + 204, j.regs, j.flags, m, fs⟩ t at last
      change j.pc = base + 204 at loc
      rw [← loc, ← m2, ← g2] at last
      refine ⟨ok, t, trace.trans last, same, fs', ?_⟩
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      cases h2 : Der.readInteger after with
      | none =>
        rw [h2] at second
        exact LaxFailure.before second saved
      | some pair =>
        obtain ⟨b, rest'⟩ := pair
        rw [h2] at second
        obtain ⟨y, ⟨pc2, old, oy, ny, _, top⟩, fieldB, endAt⟩ := second
        have left := remain.size
        have right := endAt.size
        obtain ⟨one, two⟩ := top rfl
        exact ⟨pc2, saved.trans old, ⟨x, by omega, bytes, one.trans off, two.trans nx⟩,
          ⟨y, Nat.le.intro right, fieldB, oy, ny⟩⟩

/-- Independent syntax failure reaches the checked zero-valued epilogue. -/
theorem rejectHeaders (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word body.length) (read : UserSpan p.readable data body.length)
    (field : FieldAt m data body) (bound : body.length ≤ 520)
    (bad : Der.parseLax body = none) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LaxFailure base r t) := by
  rw [parseLax_eq_contents, Option.map_eq_none_iff] at bad
  have step := laxHeaders (f := f) (fs := fs) code ex src len read field bound
  rw [bad] at step
  exact step

/-- Any valid layout, including empty and padded fields, locates the
original two INTEGER payloads before either scalar scan. -/
theorem pairedHeaders {x y : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word body.length) (read : UserSpan p.readable data body.length)
    (field : FieldAt m data body) (bound : body.length ≤ 520)
    (pair : LaxFields body a b x y) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ t.pc = base + 271 ∧ LaxSaved r t.regs ∧
      LaxContent true m data body.length (shortContent a x) t.regs ∧
      LaxContent false m data body.length (shortContent b y) t.regs) := by
  have step := laxHeaders (f := f) (fs := fs) code ex src len read field bound
  rw [laxContents_eq pair] at step
  exact step

end BtcLean.Impl.ISA.X86.Eval.PubKey
