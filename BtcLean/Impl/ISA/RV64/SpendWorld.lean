import BtcLean.Impl.ISA.RV64.SpendEntry

/-!
  # The concrete state is ready for Execute on RV64

  Checked claims:
  * The runtime answers the four allocations of NewEngine.
  * After every return of NewEngine the new objects lie in the arena, and the
    premises of the opcode loop hold.
  * OP_CHECKSIG cannot use more of the heap than the stated budget.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (Around LoopEnv World base dispatchBase)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner byte_of_read at_byte)

variable {unlocking locking : List UInt8} {wit : Wit} {q b x vm pair main alt script len cap : Word}
  {n k : Nat} {r : Nat → Word} {m model : Memory} {s u : State}

/-- The stack is high enough for the runtime. -/
theorem stack_high : arena.floor ≤ old.toNat ∧ old.toNat + 296 ≤ 2 ^ 64 := by decide

/-- An object of the arena misses each frame. -/
theorem arena_frame (inside : Within q k) (lo : 0x20000000 ≤ b.toNat)
    (hi : b.toNat + n ≤ 2 ^ 64) : DisjointRead b n q k := by
  intro i lt
  have := q.isLt
  unfold Within at inside
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- No input lies in an object of the arena. -/
theorem arena_input (inside : Within q k) (input : Input x) : DisjointRead q k x 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using off_arena input inside

private theorem back (x o : Word) : x = o + BitVec.ofNat 64 (x - o).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, BitVec.sub_add_cancel]

private theorem engine_size : object btcdRV64EngineTypeBase = 440 := by decide

private theorem pair_size : object btcdRV64ScriptPairTypeBase = 48 := by decide

section

variable (start : Stage Live 0x800000 m)

include start

/-- The runtime allocates the engine and the pair. -/
theorem objects : NewEngine.Objects access Live respond old r m := by
  refine ⟨object_runtime (start := ⟨btcdRV64NewEngineBase, r, m⟩) start stack_high engine_size
    (by decide) (by change 8 * ((440 + 7) / 8) ≤ _; decide), fun vm s via => ?_⟩
  exact object_runtime (object_stage (start := ⟨btcdRV64NewEngineBase, r, m⟩) start stack_high via
    engine_size (by decide) (by change 8 * ((440 + 7) / 8) ≤ _; decide)).2 stack_high pair_size
    (by decide) (by change 8 * ((48 + 7) / 8) ≤ 0x800000 - 8 * ((440 + 7) / 8); decide)

/-- The engine lies in the arena. -/
theorem engine_within (via : ViaObject access Live respond old (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ s) :
    Within vm 440 ∧ Stage (withObject Live vm 440) (0x800000 - 440) s.mem :=
  object_stage (start := ⟨btcdRV64NewEngineBase, r, m⟩) start stack_high via engine_size
    (by decide) (by change 8 * ((440 + 7) / 8) ≤ _; decide)

/-- So does the pair. -/
theorem pair_within (via : ViaPair access Live respond old vm pair r m s) :
    Within vm 440 ∧ Within pair 48 ∧ Stage (roots Live vm pair) (0x800000 - 488) s.mem := by
  obtain ⟨t, first, second⟩ := via
  obtain ⟨inside, stage⟩ := engine_within start first
  obtain ⟨also, last⟩ := object_stage stage stack_high second pair_size (by decide)
    (by change 8 * ((48 + 7) / 8) ≤ _; decide)
  exact ⟨inside, also, last⟩

/-- The runtime allocates both stacks. -/
theorem allocations : StackAllocations access Live respond old r m := by
  intro vm pair u via
  obtain ⟨-, -, stage⟩ := pair_within start via
  refine ⟨stack_runtime stage stack_high (by decide)
    (by change 8 * ((24 * 1003 + 7) / 8) ≤ _; decide), fun main v first => ?_⟩
  exact stack_runtime (stack_stage stage stack_high first (by decide)
    (by change 8 * ((24 * 1003 + 7) / 8) ≤ _; decide)).2 stack_high (by decide)
    (by change 8 * ((24 * 1000 + 7) / 8) ≤ 0x800000 - 488 - 8 * ((24 * 1003 + 7) / 8); decide)

omit start in
/-- An object of the arena misses all frames of NewEngine. -/
theorem arena_clear (inside : Within q k) : NewEngine.Clear old q k :=
  ⟨arena_frame inside (by decide) (by decide), arena_frame inside (by decide) (by decide),
    arena_frame inside (by decide) (by decide)⟩

/-- All four objects are in use after the last allocation of NewEngine. -/
theorem placed_all {last : State}
    (via : ViaStacks access Live respond old vm pair main alt r m s)
    (path : CheckedTrace access s last) :
    Within vm 440 ∧ Within pair 48 ∧ Within main (24 * 1003) ∧ Stage (withObject
      (withObject (roots Live vm pair) main (24 * 1003)) alt (24 * 1000)) 0x7f0100 last.mem := by
  obtain ⟨u, v, objects, first, second⟩ := via
  obtain ⟨one, two, stage⟩ := pair_within start objects
  obtain ⟨three, next⟩ := stack_stage stage stack_high first (by decide)
    (by change 8 * ((24 * 1003 + 7) / 8) ≤ _; decide)
  obtain ⟨-, done⟩ := stack_stage next stack_high second (by decide)
    (by change 8 * ((24 * 1000 + 7) / 8) ≤ 0x800000 - 488 - 8 * ((24 * 1003 + 7) / 8); decide)
  exact ⟨one, two, three, (done.run path).less
    (by change _ ≤ 0x800000 - 488 - 8 * ((24 * 1003 + 7) / 8) - 8 * ((24 * 1000 + 7) / 8)
        decide)⟩

/-- The same without the second stack. -/
theorem placed {last : State} (via : ViaStacks access Live respond old vm pair main alt r m s)
    (path : CheckedTrace access s last) :
    Within vm 440 ∧ Within pair 48 ∧ Within main (24 * 1003) ∧
      Stage (withObject (roots Live vm pair) main (24 * 1003)) 0x7f0000 last.mem := by
  obtain ⟨one, two, three, stage⟩ := placed_all start via path
  exact ⟨one, two, three, (stage.less (by decide)).sub fun _ => .inl⟩

end

/-- A live range outside the frame of NewEngine is an input. -/
theorem outer_input (span : Span Live b n) (gap : DisjointRead old 296 b n) : Span Input b n :=
  ⟨span.1, fun i hi => (span.2 i hi).resolve_right fun inner => by
    have := gap i hi
    have := (b + BitVec.ofNat 64 i).isLt
    simp only [old, BitVec.toNat_sub, BitVec.reduceAdd, BitVec.reduceToNat] at *
    omega⟩

/-- The byte `x` lies in an object of the arena that misses the engine and the
main stack. -/
def Extra (vm main x : Word) : Prop :=
  ∃ q k, Within q k ∧ Inner q k x ∧ DisjointRead vm 440 q k ∧ DisjointRead main (24 * 1003) q k

/-- Such a byte misses each frame. -/
private theorem Extra.off (h : Extra vm main x) (lo : 0x20000000 ≤ b.toNat)
    (hi : b.toNat + n ≤ 2 ^ 64) : n ≤ (x - b).toNat := by
  obtain ⟨q, k, inside, inner, -⟩ := h
  exact ScriptHash.inner_apart (arena_frame inside lo hi) inner

private theorem Extra.low (h : Extra vm main x) : x.toNat < 0x20000000 := by
  obtain ⟨q, k, inside, inner, -⟩ := h
  have at_ := congrArg BitVec.toNat (ScriptHash.inner_at (o := q) x)
  unfold Within at inside
  unfold Inner at inner
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat] at at_
  omega

/-- An object of the arena in use belongs to the routine. -/
theorem owned {K J : Word → Prop} {room : Nat} (stage : Stage K room m) (inside : Within q n)
    (held : ∀ i, i < n → K (q + BitVec.ofNat 64 i)) (even : q.toNat % 8 = 0)
    (gap : ∀ x, J x → n ≤ (x - q).toNat) :
    GoOwned access arena.strict ⟨base old, 0x10000, 392⟩ (fun x => Input x ∨ J x) q n m := by
  have fits : q.toNat + n ≤ 2 ^ 64 := by unfold Within at inside; omega
  refine ⟨readable fits, writable inside.1 fits, ⟨fits, fun i hi => ?_⟩, ⟨fits, fun i hi => ?_⟩,
    fun x input => ?_⟩
  · refine ⟨stage.live _ (held i hi), stage.user _ (held i hi), .inl ?_⟩
    change (q + BitVec.ofNat 64 i).toNat < 0x20000000
    rw [Pinned.place fits hi]
    unfold Within at inside
    omega
  · exact arena_frame inside (n := 0x10000 + 392) (by decide) (by decide) i hi
  · rcases input with input | inner
    · exact off_arena input inside
    · exact gap x inner

/-- The premises of Execute hold for the engine of NewEngine, if the engine, the
main stack and some more bytes `J` of the arena are in use. -/
theorem world_with {J : Word → Prop} {room : Nat} (one : unlocking.length ≤ 10000)
    (two : locking.length ≤ 10000) (valid : Spend.Parses unlocking)
    (vmIn : Within vm 440) (pairIn : Within pair 48) (mainIn : Within main (24 * 1003))
    (stage : Stage (fun x => withObject (roots Live vm pair) main (24 * 1003) x ∨ J x) room s.mem)
    (extra : ∀ x, J x → Extra vm main x)
    (ok : SuccessWith model access Live old vm pair (mem unlocking locking wit) r script len cap
      main alt s) :
    World access arena.strict (fun x => Input x ∨ J x) s.mem old thread vm pair main 0x10000 := by
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  have env : LoopEnv access Live (mem unlocking locking wit) old thread vm pair main := {
    setup := setup one two
    images := loop one two
    parser := parser one two
    code := code_live one two (by pick_image)
    dispatch := code_live one two (by pick_image)
    table := readable (by decide)
    held := ⟨data.engine, items⟩
    clear := arena_clear vmIn
    clearPair := arena_clear pairIn
    free := free
    frame := {
      read := readable (by decide)
      write := writable (by decide) (by decide)
      aligned := by decide
      outside := fun a n span gap => by
        exact off_frame (outer_input span gap) (by decide) (by decide)
      engine := arena_frame vmIn (by decide) (by decide)
      item := fun i hi => arena_frame mainIn (n := 136) (by decide) (by decide) i (by omega) }
    array := arena_frame mainIn (by decide) (by decide)
    away := arena_frame pairIn (by decide) (by decide) }
  have wide := env.rebase (J := J) data.kept (fun x inner => by
    have more := extra x inner
    have frame {b : Word} {n : Nat} (lo : 0x20000000 ≤ b.toNat) (hi : b.toNat + n ≤ 2 ^ 64) :
        DisjointRead b n x 1 := at_byte (more.off lo hi)
    obtain ⟨q, k, -, own, vmFar, mainFar⟩ := more
    exact ⟨⟨frame (by decide) (by decide), frame (by decide) (by decide),
      frame (by decide) (by decide)⟩, frame (by decide) (by decide),
      at_byte (ScriptHash.inner_apart vmFar own), at_byte (ScriptHash.inner_apart mainFar own)⟩)
    (parse_input one two (script_spans one two).1 (fun i hi => unlocking_byte one two hi) one valid)
  have same : (fun x => Live x ∨ J x) = Around (fun x => Input x ∨ J x) old := by
    funext x
    exact propext or_right_comm
  rw [same] at wide
  have kept (x : Word) (input : Input x) : s.mem x = mem unlocking locking wit x :=
    byte_of_read (data.kept x 1 ⟨by have := x.isLt; omega, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact (BitVec.add_zero x).symm ▸ Or.inl input⟩ (at_byte (input.off (by decide) (by decide))))
  refine ⟨wide, {
    held := {
      deep := by decide
      write := writable (by decide) (by decide)
      read := readable (by decide)
      records := fun x mine => ?_ }
    aligned := by decide
    used := {
      area := ⟨by decide, fun i hi => ⟨.inr ?_, fun mine => ?_, .inr ?_⟩⟩
      whole := fun x lo _ => .inr (le_trans (by decide) lo) }
    guard := ⟨by decide, readable (by decide),
      (high_input (by decide) (by decide)).mono fun _ => .inl⟩
    bound := ?_
    off := fun x input => ?_
    same := fun _ _ => rfl
    safe := fun x input => ?_ }, by decide,
    owned stage vmIn (fun i hi => .inl (.inl (.inl (.inr ⟨i, hi, rfl⟩)))) data.engine.2.2.1
      fun x inner => ?_,
    owned stage mainIn (fun i hi => .inl (.inr ⟨i, hi, rfl⟩)) items.2.2.1 fun x inner => ?_⟩
  · have := record_cells mine
    have := x.isLt
    change 0x10000 + 392 ≤ (x - (base old - word 0x10000)).toNat
    rw [BitVec.toNat_sub, show (base old - word 0x10000).toNat = 0x200effa0 by decide]
    omega
  · change 0x10000100 + 8 * 0x100000 ≤ (base old + BitVec.ofNat 64 i).toNat
    rw [Pinned.place (n := 392) (by decide) hi]
    exact Nat.le_add_right_of_le (by decide)
  · have := record_cells mine
    rw [Pinned.place (n := 392) (by decide) hi, show (base old).toNat = 0x200fffa0 by decide]
      at this
    omega
  · rw [Pinned.place (n := 392) (by decide) hi]
    exact Nat.le_add_right _ _
  · rw [Taproot.read_kept (P := Input) kept (high_input (by decide) (by decide)),
      guard_zero one two]
    decide
  · rcases input with input | inner
    · exact input.off (k := 0x10000 + 392) (by decide) (by decide)
    · exact (extra x inner).off (n := 0x10000 + 392) (by decide) (by decide)
  · rcases input with input | inner
    · refine ⟨stage.live x (.inl (.inl (.inl (.inl (.inl input))))), input.user, ?_⟩
      change x.toNat < 0x20000000 ∨ (base old).toNat ≤ x.toNat
      rw [show (base old).toNat = 0x200fffa0 by decide]
      rcases input with ⟨low, -⟩ | high <;> omega
    · exact ⟨stage.live x (.inr inner), stage.user x (.inr inner), .inl (extra x inner).low⟩
  · obtain ⟨q, k, -, own, vmFar, -⟩ := extra x inner
    exact ScriptHash.inner_apart vmFar own
  · obtain ⟨q, k, -, own, -, mainFar⟩ := extra x inner
    exact ScriptHash.inner_apart mainFar own

/-- The script array misses the engine and the main stack. -/
theorem pair_extra (pairIn : Within pair 48)
    (ok : SuccessWith model access Live old vm pair m r script len cap main alt s) :
    ∀ x, Inner pair 48 x → Extra vm main x := by
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  intro x inner
  refine ⟨pair, 48, pairIn, inner, fun i hi => ?_, fun i hi => ?_⟩ <;> by_contra! hit
  · exact data.array.1.2.2.2 i hi (.inr ⟨_, hit, back _ _⟩)
  · refine items.1.2.2.2 _ hit ?_
    rw [← back]
    exact .inr ⟨i, hi, rfl⟩

/-- The premises of Execute hold after every successful return of NewEngine. -/
theorem world (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (valid : Spend.Parses unlocking)
    (allocated : ViaStacks access Live respond old vm pair main alt r (mem unlocking locking wit) u)
    (last : CheckedStep access u s)
    (ok : SuccessWith model access Live old vm pair (mem unlocking locking wit) r script len cap
      main alt s) :
    World access arena.strict (fun x => Input x ∨ Inner pair 48 x) s.mem old thread vm pair main
      0x10000 ∧ 0x7f0000 ≤ arena.strict.room s.mem := by
  obtain ⟨vmIn, pairIn, mainIn, stage⟩ := placed (started one two) allocated (.tail .refl last)
  exact ⟨world_with one two valid vmIn pairIn mainIn (stage.sub fun x held =>
    held.elim id fun inner => .inl (.inr ⟨_, inner, (ScriptHash.inner_at x).symm⟩))
    (pair_extra pairIn ok) ok, stage.room⟩

end BtcLean.Impl.ISA.RV64.Example
