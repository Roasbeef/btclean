import BtcLean.Impl.ISA.X86.EngineWitnessHashStep

/-!
  # The x86-64 hash epilogue and tokenizer

  Checked claims:
  * The reached engine has the same control words and tokenizer
    as the original dispatch, even with arbitrary service scratch.
  * The constructor and OP_HASH160 dispatch supply these reads.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {ret post : State}

/-- The last dispatch and original constructor for this execution
still describe the engine outside its one updated depth field. -/
def HashOriginFrom (m : Memory) (init : Nat → Word) (sig h : List UInt8)
    (heap : Memory) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  ∃ s t u w, Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      init .unknown m 0xc000 (word sig.length) (word sig.length) s ∧
    AtCounted live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1 pk
      1 25 3 1 1 169 t u w ∧
    ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
      (∀ j : Fin n, 8 ≤ (off + word j.val - 296).toNat) →
      readLE heap (window 0 + off) n = readLE w.mem (window 0 + off) n

/-- The original caller fixes the constructor flag word to zero. -/
def HashOrigin (m : Memory) (i : Nat) (sig h : List UInt8) (heap : Memory) : Prop :=
  HashOriginFrom m (Split.regs i (Script.payToPubKeyHashScript h)) sig h heap

/-- Only the constructor's flag register differs from the original caller. -/
def HashOriginWith (m : Memory) (i : Nat) (arg : Word) (sig h : List UInt8)
    (heap : Memory) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  HashOriginFrom m (fun j => if j = 8 then arg else Split.regs i pk j) sig h heap

/-- Supplying zero as the explicit flag word reproduces the original registers. -/
theorem HashOrigin.clear {heap : Memory} (origin : HashOrigin m i sig h heap) :
    HashOriginWith m i 0 sig h heap := by
  have same (pk : List UInt8) :
      (fun j => if j = 8 then 0 else Split.regs i pk j) = Split.regs i pk := by
    funext j
    split
    · subst j
      rfl
    rfl
  simpa only [HashOriginWith, same, HashOrigin] using origin

/-- The checked calls, service responses and publication preserve all
engine reads outside the stack depth, including the live tokenizer. -/
theorem RequestAt.origin (request : RequestAt m i sig h signature key v out)
    (held : DigestKept out.mem ret.mem) (placed : PlacedHash ret post) :
    HashOrigin m i sig h post.mem := by
  obtain ⟨start, pop, _⟩ := request
  obtain ⟨s, _, t, constructor, _, _, _, path, _⟩ := start
  obtain ⟨u, w, _, _, check, _, call⟩ := path
  refine ⟨s, t, u, w, constructor, check, ?_⟩
  intro off n fits excluded
  have depth : DisjointRead (window 0 + 296) 8 (window 0 + off) n :=
    DisjointRead.atOffsets _ excluded
  have slot : DisjointRead (StackPush.slot (window 2) 2) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have inRange : RV64.Span (prior 4) (window 0) 440 := priorSpan (by decide)
  have scratch : DisjointRead 0x7000 hashScratch (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have saved := call.engine off.toNat n fits
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at saved
  have data : RV64.Span (prior 4) (window 0 + off) n :=
    by simpa using inRange.field off.toNat n fits
  rw [placed.memory]
  exact (publishedRead data depth (by simpa using slot.field off.toNat n fits) _).trans
    ((held _ _ data (by simpa using scratch.field off.toNat n fits)).trans
      ((pop.keep (by simpa using frameApart.field off.toNat n fits) depth).trans saved))

/-- Every primitive scratch choice preserves the same selected
constructor and a checked dispatch with the tokenizer still live. -/
theorem HashThrough.origin {P : State → Prop}
    (run : HashThrough i count sig h signature key P) :
    HashThrough i count sig h signature key fun post =>
      HashOrigin (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
        i sig h post.mem ∧ P post := by
  obtain ⟨u, start, req, responses⟩ := run
  refine ⟨u, start, req, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := responses first
  obtain ⟨_, _, ready, held⟩ := prev.upper start
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, last⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, mid, ret, post, sum, done, resumed, returned, placed, stack, more⟩ := last third
  have keep := held.trans (returned.upper after enter done resumed)
  exact ⟨out, mid, ret, post, sum, done, resumed, returned, placed, stack,
    ready.origin keep placed, more⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
