import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryRun

/-!
  # The state of `AddToBlockIndex` once the entry has its links on x86-64

  Checked claims:
  * `EntryLinked.step`, `EntryLinked.changed`: the state survives a step that keeps these fields.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexFrame IndexSite IndexCover insertParts wroteParts
  entryParts lateParts EntryRun EntryLinked
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The new entry has its hash, its height and the links to the branch `rest`. -/
structure EntryLinked (p : Permissions) (lib : Library) (H : Heap (UserData p)) (M b : Word)
    (n : Nat) (ks : List Word) (name : Word → Hash256) (t : Shape) (x : BlockHeader) (rest : Branch)
    (fs : Word) (r : Nat → Word) (m : Memory) (z c : Word) (n' : Nat) (ks' : List Word)
    (gone : List (Word × Nat)) (d : Nat) (heap : Memory) : Prop extends
    EntryRun p lib H M b n ks name t x fs r m z c n' ks' gone d heap where
  /-- The fields of the header. -/
  fields : EntryFields z x heap
  /-- The entry points to the block hash of its node. -/
  named : readLE heap (z + 40#64) 8 = z + 8#64
  /-- The previous entry. -/
  previous : readLE heap (z + 48#64) 8 = rest.tip
  /-- The entry further back, if there is one. -/
  skip : readLE heap (z + 56#64) 8 = 0#64 ∨
    readLE heap (z + 56#64) 8 = (rest.below (skipHeight rest.length)).tip
  /-- The height. -/
  height : readLE heap (z + 64#64) 4 = BitVec.ofNat 64 rest.length
  /-- The stack has the address of the entry. -/
  saved : readLE heap (r 4 - 272#64) 8 = z + 40#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' d e : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r : Nat → Word} {m heap fin : Memory}
  {gone S : List (Word × Nat)}

/-- The state survives a step that keeps these fields. -/
theorem EntryLinked.step
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (step : Since H [] S e heap fin) (same : Frozen (user p) heap fin)
    (inside : ∀ s ∈ S, ∃ q ∈ entryParts z r, Part s q)
    (links : Copy heap fin (z + 40#64) (z + 40#64) 28)
    (one : Copy heap fin (z + 112#64) (z + 112#64) 16)
    (two : Copy heap fin (z + 132#64) (z + 132#64) 48)
    (top : Copy heap fin (r 4 - 272#64) (r 4 - 272#64) 8) :
    EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone (d + e) fin := by
  obtain ⟨run, fields, named, previous, skip, height, saved⟩ := run
  exact ⟨run.step site step same inside, fields.copied one two, by x_fact, by x_fact,
    by rwa [show readLE fin (z + 56#64) 8 = readLE heap (z + 56#64) 8 by x_fact],
    by x_fact, by x_fact⟩

/-- Stores apart from these fields are such a step. -/
theorem EntryLinked.changed
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (changes : Changes S heap fin) (own : ∀ s ∈ S, Span (writes p) s.1 s.2)
    (inside : ∀ s ∈ S, ∃ q ∈ entryParts z r, Part s q)
    (gap : ∀ s ∈ S, Apart s (z + 40#64, 28) ∧ Apart s (z + 112#64, 16) ∧
      Apart s (z + 132#64, 48) ∧ Apart s (r 4 - 272#64, 8)) :
    EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d fin :=
  run.step site (run.stores site changes inside) (changes_frozen changes own) inside
    (changes_copy changes fun s mem => (gap s mem).1)
    (changes_copy changes fun s mem => (gap s mem).2.1)
    (changes_copy changes fun s mem => (gap s mem).2.2.1)
    (changes_copy changes fun s mem => (gap s mem).2.2.2)

end BtcLean.Impl.ISA.X86.Chain
