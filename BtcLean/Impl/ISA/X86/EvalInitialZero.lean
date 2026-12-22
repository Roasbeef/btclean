import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFirst
import BtcLean.Impl.ISA.X86.EvalCopyReturn
import BtcLean.Impl.ISA.Core.StackItemsBacking

/-!
  # The first empty signature slot in x86-64 EvalScript

  OP_0 allocates just one header. Both the payload and the temporary
  reader vector are null, so the first data allocation belongs to the key.

  Checked claims:
  * A nonempty suffix reaches the position update with one occupied slot.
  * The slot and reader contain only null pointers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

/-- A single allocated slot contains a null header. All reads that
the next reader and the public return require remain available. -/
structure AfterZero (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret stop array site cursor : Word) (s : State) : Prop where
  /-- The processor reached this verifier instruction. -/
  pc : s.pc = site
  /-- The processor keeps the caller's thread base. -/
  tls : s.fsBase = fs
  /-- The interpreter and original script are still live. -/
  regs : Live sp (r 6) s.regs
  /-- The interpreter preserves the original return and image. -/
  frame : Frame p live r m low sp fs err ret stop s.mem
  /-- The only heap object is the single-slot array. -/
  alloc : StackMove.Allocation live p array
  /-- The main stack is full after this first insertion. -/
  head : Output.Header s.mem (r 7) array (array + 24) (array + 24)
  /-- The first item is present and has no payload. -/
  empty : Output.Header s.mem array 0 0 0
  /-- The temporary reader has no payload either. -/
  reader : Output.Header s.mem (sp + 288#64) 0 0 0
  /-- The script cursor has consumed exactly OP_0. -/
  iter : readLE s.mem (sp + 184#64) 8 = cursor
  /-- This push occurs on the active branch. -/
  active : (readLE s.mem (sp + 112#64) 4).truncate 32 = -1

/-- Reading OP_0 and calling the real stack copy helper reaches
the position update with one empty item, a null reader and the
same interpreter return frame. The following bytes are untouched. -/
theorem beginZero
    (prog : Program p m base sp fs err canary ret r data stop (0 :: op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (0 :: op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (0 :: op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ array s, Eval.Copy.Via p live response (base + 1094) low array ⟨base, r, f, m, fs⟩ s ∧
      AfterZero p live r m low sp fs err ret stop array (base + 723) (data + 1) s ∧
      ExitFrame p s.mem base sp fs ret err r := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, ⟨addr, tls, ⟨top, bp, obj⟩, ok, cursor, code,
      item, depth, active, minimal, last, stack, ver, refs⟩, frame, exit, count⟩ :=
    firstTokenCount (f := f) prog small (.inl rfl)
  dsimp only at addr tls top bp obj ok cursor code item depth active minimal last stack ver refs
  dsimp only at frame exit
  change (readLE mem (sp + 100#64) 4).truncate 32 = 0 at count
  subst pc seg
  obtain ⟨_, ⟨pc, rs', g, mem', seg⟩, branch, dest, thread, same, cur, fp, script⟩ :=
    Eval.Copy.dispatchWithScript (f := flags) exit top bp ok ver active code item
  dsimp only at dest thread same cur fp script
  subst pc seg mem'
  have path := run.trans branch
  have below := env.copy.key.2.2.2.1
  have key : readLE mem (fs + 40) 8 = readLE m (fs + 40) 8 := by
    rw [frame _ _ (childGap env.copy.depth below) exit.safe, pending_read m prog.caller.2.2.1]
  have resources := env.copy.after path key
  have init := stackAfterRead frame env.copy.depth env.copy.output.2.2.2
    env.reserved.away apart empty
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 1094 1190
  have ex := region_span exit.exec fits
  rw [← handler_eq] at mapped ex
  obtain ⟨⟨pc, rs'', flags', out, seg⟩, array, via, addr, tls, top', bp', saved, script', alloc,
      vector, header, keep⟩ :=
    Eval.Copy.insertWithScript (response := response) (f := g) mapped ex resources env.reserved
      cur fp exit.access (minimal.trans off) stack refs.2.2 init item
      (fun s step => runtime s (path.trans step))
  dsimp only at addr tls top' bp' saved script' vector header keep
  subst pc seg
  have later := transfer exit env.reserved env.copy.depth
    ⟨env.copy.key.1, below, exit.safe.storeField 352 24 (by decide)⟩ env.copy.key.2.2.2.2
    (via.mapped exit.image exit.exec env.reserved.image) keep
  have slot := keep.slot env.reserved env.copy.depth
  have on := (congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide) (by decide))).trans active
  obtain ⟨_, u, trace, site, thread, ⟨rsp, rbp, r12⟩, same⟩ :=
    Eval.Copy.copiedAt (f := flags') (fs := fs) later.image later.exec later.access later.write
      later.alt later.last top' bp' saved env.copy.output.2.1 header on
  have closed := (via.prepend path).append trace
  refine ⟨array, u, closed, ⟨site, thread, ⟨rsp, rbp, r12.trans (script'.trans
    (script.trans obj))⟩, ?_, alloc, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals rw [same]
  · refine ⟨later.kept, ?_, ?_, ?_, ?_, ?_, later.slot, ?_, ?_,
      later.one, later.alt, later.last, ?_, ?_⟩
    · simp (disch := decide) only [References, slot]
      exact refs
    · rw [slot _ _ (by decide) (by decide), depth]
    · rw [slot _ _ (by decide) (by decide), count]
    · rw [slot _ _ (by decide) (by decide), minimal, off]
    · rw [slot _ _ (by decide) (by decide), last]
    · rw [slot _ _ (by decide) (by decide), stack]
    · rw [slot _ _ (by decide) (by decide), ver]
    · intro a n reg gap
      exact (keep a n ⟨reg.1, reg.2.1, gap.storeField 352 24 (by decide)⟩ reg.2.2).trans
        (frame _ _ (childGap env.copy.depth reg.2.1) gap)
    intro a text img exec span
    exact via.mapped (preserve path img exec) exec span
  · exact header
  · exact vector
  · simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, slot]
    simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using item
  · exact (slot _ _ (by decide) (by decide)).trans cursor
  · exact on
  exact later

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
