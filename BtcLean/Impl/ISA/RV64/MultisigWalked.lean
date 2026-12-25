import BtcLean.Impl.ISA.RV64.MultisigRemoving
import BtcLean.Impl.ISA.RV64.MultisigReturn

/-!
  # The memory of the walk of btcd's RV64 opcodeCheckMultiSig

  The walk over the keys reads both tables and the script code. It writes its
  frame and the last two bytes of the signature records.

  Checked claims:
  * The facts of the walk survive the writes to the frame, the calls of proved
    functions and the calls of the library.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Segwit (Fields covers puts look)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame that the walk leaves alone. -/
def walkWords (c : Call) (keys sigs src : Word) (cap size : Nat) : List (Nat × Word) :=
  [(160, word size), (168, word cap), (312, src), (288, sigs), (128, word c.sigs.length),
    (184, word c.keys.length), (328, keys), (0, c.back), (640, c.vm), (352, c.vm + 288),
    (600, c.outer)]

/-- The memory facts of the walk. -/
structure Walked (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost : Nat) (l : List (Nat × Word))
    (m : Memory) : Prop where
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start c.below (c.ops + c.keys.length) cost l m
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs m
  /-- The script code. -/
  coded : Scripted p H sp depth recs src cap code m

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost more k n deep top : Nat} {flags : Script.Flags} {script code : List UInt8}
  {start m heap : Memory} {l q : List (Nat × Word)} {recs : List Word} {st : Fields}

/-- Stores to the frame. -/
theorem Walked.puts (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (mem : heap = Segwit.puts m sp st)
    (cover : covers [(0, 520)] st = true)
    (next : q.map (fun r => look r.1 st (l.lookup r.1)) = q.map (fun r => some r.2)) :
    Walked p H I sp depth c flags start keys sigs recs src cap code cost q heap := by
  obtain ⟨paused, spent⟩ := h.paused.puts frame mem cover (by decide) next
  exact ⟨paused, h.tables.spent h.paused.lower spent (.frame (by decide)),
    h.coded.spent h.paused.frame.held spent (.one (by decide))⟩

/-- A call that changes only its argument slots. -/
theorem Walked.call (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (spent : GoSpent H sp [(sp + word 8, top)] more m heap)
    (inner : FrameWords.Inner l (8 + top) 648 = true) (fits : 8 + top ≤ 520) :
    Walked p H I sp depth c flags start keys sigs recs src cap code (cost + more) l heap := by
  have paused := h.paused.call (rs := []) frame spent inner (by omega)
    (fun _ no => by cases no) (fun _ _ _ no => by cases no) fun _ no => by cases no
  exact ⟨paused, h.tables.spent h.paused.lower spent (.frame fits),
    h.coded.spent h.paused.frame.held spent (.one (by omega))⟩

/-- A call of a proved function whose frame base lies `k` bytes lower. -/
theorem Walked.stepped
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (step : StackArea.Step H ((⟨sp, depth, 648⟩ : StackArea).callee k deep n) more m heap)
    (low : k + deep ≤ depth) (args : n ≤ k + (8 + top))
    (inner : FrameWords.Inner l (8 + top) 648 = true) (fits : 8 + top ≤ 520)
    (link : ∀ i < 8, heap (sp + word i) = m (sp + word i)) :
    Walked p H I sp depth c flags start keys sigs recs src cap code (cost + more) l heap ∧
      GoSpent H sp [(sp + word 8, top)] more m heap := by
  obtain ⟨-, spent⟩ := h.paused.stepped frame step low args inner (by omega) link
  exact ⟨h.call frame spent inner fits, spent⟩

/-- Fewer known words. -/
theorem Walked.pick (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (found : q.map (fun r => l.lookup r.1) = q.map (fun r => some r.2)) :
    Walked p H I sp depth c flags start keys sigs recs src cap code cost q m :=
  { h with paused := { h.paused with words := h.paused.words.pick found } }

/-- A higher bound on the heap use. -/
theorem Walked.raise
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (le : cost ≤ more) :
    Walked p H I sp depth c flags start keys sigs recs src cap code more l m :=
  { h with paused := h.paused.raise le }

/-- A word of the frame that is not eight bytes long. -/
theorem Walked.byte (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (spent : GoSpent H sp [(sp + word 8, top)] more m heap) {off : Nat} (low : 8 + top ≤ off)
    (high : off + n ≤ 648) : readLE heap (sp + word off) n = readLE m (sp + word off) n :=
  spent.read (h.paused.frame.slot high) (.single (Segwit.gap_disjoint (by omega) (by omega)
    (by omega)))

end BtcLean.Impl.ISA.RV64.Multisig
