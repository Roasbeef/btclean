import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Known
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Ready

/-!
  # The end of `AcceptBlockHeader` for an accepted header in Core on x86-64

  `AddToBlockIndex` has returned the entry. The function stores it for the caller and writes a
  message into the log. The level of the message depends on `IsInitialBlockDownload`.

  Checked claims:
  * `accept_tail`: the function is about to return true, and the caller has the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (Printable)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p q : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log z : Word}
  {R : List (Word × Nat)} {d cost : Nat} {t : Text} {r w : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- A call that changes the stack and returns new blocks keeps the place for the entry. The call
pushes the return address first. -/
private theorem place_copy {gone S : List (Word × Nat)} {ts : List Text} {old out : Memory}
    (now : Inside p H fs x R d ts r m heap) (site : Site p q lib H P genesis I x fs a c cost r m)
    (keeps : H.Keeps (gone ++ S) old out) (push : Changes [AcceptHeader.deep r] heap old)
    (all : stackOf r ∈ R) (new : ∀ s ∈ gone, Unused H m s) (gap : ∀ s ∈ S, Part s (stackOf r))
    (given : r 1 ≠ 0#64 → readLE heap (r 1) 8 = z) :
    r 1 ≠ 0#64 → readLE out (r 1) 8 = z := by
  intro some
  obtain ⟨_, taken, away, _⟩ := site.place some
  have away : Apart (stackOf r) (r 1, 8) := away.mono (.head (by decide))
  have first : Copy heap old (r 1) (r 1) 8 := changes_copy push
    (List.forall_mem_singleton.mpr (away.mono (by region)))
  have second : Copy old out (r 1) (r 1) 8 := fun _ lt =>
    keeps.byte ((now.pushed site all push).1.texts.step.owned taken) (fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ((new s mem).apart taken).reads
      · exact (away.mono (gap s mem)).reads) lt
  have := given some
  x_fact

/-- The registers and the local variable while the function writes the last message. -/
private structure Late (r w : Nat → Word) (heap : Memory) : Prop where
  w4 : w 4 = r 4 - 232#64
  w5 : w 5 = r 4 - 8#64
  w13 : w 13 = r 4 - 136#64
  df : Forward w
  state : readLE heap (r 4 - 192#64) 8 = r 2

set_option maxRecDepth 65536 in
/-- The function returns the block of the message. -/
private theorem tail_drop (now : Inside p H fs x R d [t] r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (t1 : t.at_ = r 4 - 136#64) (regs : Late r w heap)
    (given : r 1 ≠ 0#64 → readLE heap (r 1) 8 = z) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 563#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Accepted p H fs R d r z m)) := by
  obtain ⟨w4, w5, w13, df, s2⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := t1) (w4 := by x_fact) (w7 := by x_fact))
    with q1 out1 same1 keeps1 ⟨next1, stay1, _⟩
  have given := place_copy now site keeps1 (by region) all (now.texts.new t (.head _))
    (by simpa using by region) given
  have now := next1 same1
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 198
  exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, now.frame, now.same,
    now.texts.step, given⟩

set_option maxRecDepth 65536 in
/-- The function writes the message. The arguments are on the stack. -/
private theorem tail_print (now : Inside p H fs x R d [t] r m heap)
    (site : Site p q lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (small : t.size + 1 ≤ 2 ^ 20)
    (t1 : t.at_ = r 4 - 136#64) (w4 : w 4 = r 4 - 264#64) (w5 : w 5 = r 4 - 8#64)
    (w13 : w 13 = r 4 - 136#64) (df : Forward w) (s2 : readLE heap (r 4 - 192#64) 8 = r 2)
    (format : readLE heap (r 4 - 256#64) 8 = 0xc36a23#64)
    (one : readLE heap (r 4 - 248#64) 8 = r 4 - 136#64)
    (given : r 1 ≠ 0#64 → readLE heap (r 1) 8 = z) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 530#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Accepted p H fs R (d + 4) r z m)) := by
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s2
  x_run code'
  x_heap (now.tellOne site cover all (few := by omega) (mem := .head _) (small := small)
    (at_ := t1) (w4 := by x_fact) (names := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩)
    (format := by x_fact) (one := by x_fact)) with q1 out1 same1 keeps1 ⟨next1, stay1, locals1⟩
  have given := place_copy (gone := []) now site keeps1 (by region) all (by simp)
    (by simpa using by region) given
  have s2 := state_kept locals1 s2
  have now := next1 same1
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 563
  exact tail_drop now site cover all t1 ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    given

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
