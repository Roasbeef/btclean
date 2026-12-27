import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # Finished objects in writable memory on RV64

  A reader builds objects in memory that the program may write. Later code
  only reads them. The layout predicates ask for bytes that the program never
  writes. A finished object meets them under smaller permissions, which leave
  out its own bytes.

  Checked claims:
  * `shut_frozen`: a step that leaves the sealed bytes alone keeps every
    predicate about them.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The permissions `p` without writes to the bytes of `set`. -/
def shut (p : Permissions) (set : Word → Prop) : Permissions where
  executable := p.executable
  readable := p.readable
  writable x := p.writable x ∧ ¬set x
  protectedCode x run own := p.protectedCode x run own.1

variable {p : Permissions} {set more : Word → Prop} {m heap : Memory} {r : Word × Nat} {al : Nat}

/-- The program never writes a sealed range. -/
theorem shut_fixed (h : ∀ x, Hits r x → set x) : Fixed (shut p set).writable r :=
  fun x hit own => own.2 (h x hit)

/-- A sealed range that the program can read. -/
theorem shut_given (shown : Shown p.readable al r) (h : ∀ x, Hits r x → set x) :
    Given (shut p set) al r := ⟨shown, shut_fixed h⟩

/-- A step that leaves the sealed bytes alone and changes writable bytes only. -/
theorem shut_frozen (keep : Frozen p m heap) (same : ∀ x, set x → heap x = m x) :
    Frozen (shut p set) m heap := fun x fixed => by
  by_cases own : set x
  · exact same x own
  · exact keep x fun write => fixed ⟨write, own⟩

/-- Fewer writable bytes: the permissions `q` allow the same reads as `p` and
no other writes. -/
structure Tighter (p q : Permissions) : Prop where
  /-- The same bytes can be read. -/
  read : q.readable = p.readable
  /-- No other byte can be written. -/
  write : ∀ x, q.writable x → p.writable x

/-- Sealing more bytes leaves fewer writable ones. -/
theorem shut_tighter (h : ∀ x, set x → more x) : Tighter (shut p set) (shut p more) :=
  ⟨rfl, fun x own => ⟨own.1, fun mem => own.2 (h x mem)⟩⟩

/-- Sealing leaves fewer writable bytes. -/
theorem shut_tight : Tighter p (shut p set) := ⟨rfl, fun _ own => own.1⟩

end BtcLean.Impl.ISA.RV64.Parse
