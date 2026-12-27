import BtcLean.Impl.ISA.RV64.EngineNestedCalled
import BtcLean.Impl.ISA.RV64.ModelCaller

/-!
  # The linked code and the frames of NewEngine in the example on RV64

  Checked claims:
  * The example memory holds the linked code and data of NewEngine and of all its callees.
  * All frames below NewEngine miss the memory that its caller relies on.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

set_option maxRecDepth 65536

variable {c : Scene} {flags : Script.Flags} {ctx : SpendContext}
  {amount link purse object cache a : Word} {n depth : Nat}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- The runtime has given away nothing. -/
theorem start_used (l : c.Fits) : arena.used c.start = 0 := by
  rw [GoBump.used, show arena.slot = counter from rfl,
    word_loaded l (v := 0) (field_mem (by simp [fields]))]
  exact Nat.min_eq_right (Nat.zero_le _)

/-- The limit of the goroutine is zero. -/
theorem start_guard (l : c.Fits) : readLE c.start (thread + 16) 8 = 0 :=
  word_loaded l (field_mem (by simp [fields]))

/-- The code and the data of NewEngine. -/
theorem engine_setup (l : c.Fits) : Setup permissions live root c.start where
  engine := coded l (t := (btcdRV64NewEngineBase, btcdRV64NewEngine)) (by find_symbol code)
  jump := coded l (t := (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (by find_symbol code)
  allocator := coded l (t := (btcdRV64NewObjectBase, btcdRV64NewObject)) (by find_symbol code)
  engineType := described l (t := (btcdRV64EngineTypeBase, btcdRV64EngineType))
    (by find_symbol data)
  pairType := described l (t := (btcdRV64ScriptPairTypeBase, btcdRV64ScriptPairType))
    (by find_symbol data)
  flag := Low.read (by unfold Low; decide) (by decide)
  protectedFlag := Low.live (by unfold Low; decide)
  separate := Low.apart (by unfold Low; decide) (by decide) (by decide)
  disabled := barrier_off l
  frame := ⟨interval (by decide) fun x lo _ => .inr (.inr lo),
    interval (by decide) fun x lo _ => .inr (.inr (le_trans (by decide) lo))⟩
  read := stacked (fun _ => readable_high) (by decide) (by decide)
  write := stacked (fun _ h => h) (by decide) (by decide)
  aligned := by decide

/-- The tokenizer and its tables. -/
theorem parser_image (l : c.Fits) : ParserImage permissions live c.start root thread where
  parser := coded l (t := (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses))
    (by find_symbol code)
  next := coded l (t := (btcdRV64NextBase, btcdRV64Next)) (by find_symbol code)
  guard := Low.live (by unfold Low; decide)
  apart := Low.apart (by unfold Low; decide) (by decide) (by decide)
  room := by
    rw [start_guard l]
    decide
  pointer := Low.live (by unfold Low; decide)
  records := Low.live (by unfold Low; decide)
  hits := Low.live (by unfold Low; decide)
  tables := tables l

/-- The function that looks for other opcodes than pushes. -/
theorem push_image (l : c.Fits) : PushImage permissions live c.start root := by
  refine ⟨coded l (t := (btcdRV64PushOnlyBase, btcdRV64PushOnly)) (by find_symbol code),
    fun op => ?_⟩
  have := (opcode_low (n := 1) op 0 (by decide)).1.read (Nat.mod_one _)
  rwa [show ∀ a : Word, a + word 0 = a from fun a => BitVec.add_zero a] at this

/-- The runtime function that makes a stack. -/
theorem stack_setup (l : c.Fits) : StackSetup permissions live root c.start where
  jump := coded l (t := (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (by find_symbol code)
  allocator := coded l (t := (btcdRV64MakeSliceBase, btcdRV64MakeSlice)) (by find_symbol code)
  element := described l (t := (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (by find_symbol data)

/-- The functions that find a witness program. -/
theorem native_image (l : c.Fits) : BuildWitness.NativeImage permissions live c.start root :=
  ⟨⟨coded l (t := (btcdRV64BuildWitnessProgramBase, btcdRV64BuildWitnessProgram))
      (by find_symbol code),
    coded l (t := (btcdRV64IsWitnessProgramBase, btcdRV64IsWitnessProgram))
      (by find_symbol code)⟩,
    coded l (t := (btcdRV64ExtractWitnessProgramInfoBase, btcdRV64ExtractWitnessProgramInfo))
      (by find_symbol code)⟩

/-- The function that finds the redeem script. -/
theorem final_image (l : c.Fits) :
    Loaded live root c.start btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData
      (TextAccess permissions btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size) :=
  coded l (t := (btcdRV64FinalOpcodeDataBase, btcdRV64FinalOpcodeData)) (by find_symbol code)

/-- The function that looks for the spent output. -/
theorem fetch_image (l : c.Fits) :
    Loaded live root c.start btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess permissions btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size) :=
  coded l (t := (btcdRV64FetchInputPrevOutBase, btcdRV64FetchInputPrevOut)) (by find_symbol code)

/-- The functions that build and compare the push of a redeem script. -/
theorem push_code (l : c.Fits) : NewEngine.PushCode permissions live c.start root where
  body := coded l (t := (btcdRV64CanonicalDataPushBase, btcdRV64CanonicalDataPush))
    (by find_symbol code)
  single := described l (t := (btcdRV64TrueTypeBase, btcdRV64TrueType)) (by find_symbol data)
  toGrow := coded l (t := (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (by find_symbol code)
  grow := coded l (t := (btcdRV64GrowSliceBase, btcdRV64GrowSlice)) (by find_symbol code)
  byte := described l (t := (btcdRV64ByteTypeBase, btcdRV64ByteType)) (by find_symbol data)
  toMove := coded l (t := (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline))
    (by find_symbol code)
  move := coded l (t := (btcdRV64MemmoveBase, btcdRV64Memmove)) (by find_symbol code)
  toEqual := coded l (t := (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline))
    (by find_symbol code)
  equal := coded l (t := (btcdRV64MemEqualBase, btcdRV64MemEqual)) (by find_symbol code)
  scalar := ⟨scalar l, readable_pos (by decide), Low.live (by unfold Low; decide),
    Low.apart (by unfold Low; decide) (by decide) (by decide)⟩

/-- The code and the data for the signature opcodes. -/
theorem signature_image (l : c.Fits) :
    SignatureImage permissions c.hashes signing silent given c.start where
  texts t mem := linked l (check_texts t mem)
  datas t mem := constant l (check_datas t mem)
  barrier := ⟨(Low.held (by unfold Low; decide)).mono fun _ h => ⟨given_readable h, h⟩,
    barrier_off l⟩
  slot := (Low.held (by unfold Low; decide)).mono fun _ h => ⟨given_readable h, h⟩
  records := (Low.held (by unfold Low; decide)).mono fun _ h => ⟨given_readable h, h⟩
  hits := (Low.held (by unfold Low; decide)).mono fun _ h => ⟨given_readable h, h⟩
  tables := tables l
  scalar := ⟨⟨(loop_image l).scalar.1, (loop_image l).scalar.2.1⟩, scalar l⟩
  images F mem x here := by
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨held, eq⟩ := hash_image l here
      exact ⟨⟨given_readable held, held⟩, eq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
    rcases rest with rfl | rfl <;> exact False.elim here

/-- A range that the caller relies on lies below the stack if it misses the frame of
NewEngine. Hence it misses all other frames. -/
theorem live_apart {b : Word} {k : Nat} (alive : Span live a n) (away : DisjointRead root 296 a n)
    (high : 2 ^ 55 ≤ b.toNat) (fits : b.toNat + k ≤ root.toNat + 296) :
    DisjointRead b k a n := by
  have at_ : root.toNat = 0xbfffffffffff60 := by decide
  intro j lt
  have here := alive.2 j lt
  have apart := away j lt
  unfold live at here
  rw [BitVec.toNat_sub, at_] at apart
  rw [at_] at here
  rw [BitVec.toNat_sub]
  have := (a + BitVec.ofNat 64 j).isLt
  omega

/-- All frames of NewEngine's callees miss what the caller relies on. -/
theorem stack_clear : StackClear live root := fun _ _ alive away =>
  ⟨away, live_apart alive away (by decide) (by decide),
    live_apart alive away (by decide) (by decide)⟩

/-- An object of the arena misses all frames. -/
theorem object_clear (high : 0x4000000 ≤ a.toNat) (low : a.toNat + n ≤ 0xa0000000000000) :
    NewEngine.Clear root a n := by
  have one : (child root).toNat = 0xbffffffffffe80 := by decide
  have two : (Next.frame (child root)).toNat = 0xbffffffffffe18 := by decide
  have three : root.toNat = 0xbfffffffffff60 := by decide
  refine ⟨fun j lt => ?_, fun j lt => ?_, fun j lt => ?_⟩ <;>
    · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- The stack below NewEngine is deep enough for the search in a redeem script. -/
theorem redeem_stack (l : c.Fits) :
    RedeemStack permissions live respond c.start (handing cache c flags amount link purse object)
      root where
  read := stacked (fun _ => readable_high) (by decide) (by decide)
  write := stacked (fun _ h => h) (by decide) (by decide)
  free _ _ alive away := live_apart alive away (by decide) (by decide)
  objects vm pair t via := by
    obtain ⟨rfl, rfl, -⟩ := pair_place (start_used l) via
    have high : (deepest root).toNat = 0xbffffffffffda8 := by decide
    have one : (spot 0).toNat = 0x4000000 := by decide
    have two : (spot 55).toNat = 0x40001b8 := by decide
    refine ⟨fun j lt => ?_, fun j lt => ?_⟩ <;>
      · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
  room := by
    change (readLE c.start (thread + 16) 8).toNat < _
    rw [start_guard l]
    decide

end BtcLean.Impl.ISA.RV64.Model
