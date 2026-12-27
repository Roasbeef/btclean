import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.Parse.FailService

/-!
  # The contract of the functions that build a read failure in Core on RV64

  The code of the C++ runtime stays outside the proof. The contract gives the
  caller's duties and the effect of three functions. The object of a
  `std::ios_base::failure` has 32 bytes. Its constructor also stores a copy of
  the text, which takes a few requests to the allocator.

  Checked claims:
  * `leads_allocate`, `leads_category`, `leads_describe`: the caller continues
    behind each call.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data heapScratch)
open CoreSha (Back)
open Chain Wide

variable {p : Permissions}

/-- The number of requests that suffices for one failure. The constructor
joins the text with the name of the error, and both can be copied. -/
def failRoom : Nat := 8

/-- What a caller of each function must establish. A0 is the first argument,
A1 the second and A2 the third. The error code at A2 has a number and the
address of its category. -/
def FailService.needs (H : Heap (Data p)) (kind : Word) (s : State) : FailService → Prop
  | .allocate => s.regs 10 = 32#64 ∧ ∃ k, H.room s.mem (k + 1)
  | .category => True
  | .describe => Owned p.readable p.writable 16 (s.regs 10, 32) ∧
      H.Owned s.mem (s.regs 10) 32 ∧
      (∃ n ≤ 1024, TextAt p (s.regs 11) n s.mem) ∧
      Shown p.readable 8 (s.regs 12, 16) ∧ H.Owned s.mem (s.regs 12) 16 ∧
      readLE s.mem (s.regs 12) 4 = 1#64 ∧ readLE s.mem (s.regs 12 + 8#64) 8 = kind ∧
      Apart (s.regs 2 - 4096#64, 4096) (s.regs 10, 32) ∧
      Apart (s.regs 2 - 4096#64, 4096) (s.regs 12, 16) ∧
      Apart (s.regs 10, 32) (s.regs 12, 16) ∧ ∃ k, H.room s.mem (k + failRoom)

/-- What each function does. -/
def FailService.effect (H : Heap (Data p)) (kind : Word) (s t : State) : FailService → Prop
  | .allocate => H.Grant (heapScratch s) s.mem t.mem 32 (t.regs 10)
  | .category => H.Quiet (heapScratch s) s.mem t.mem ∧ t.regs 10 = kind
  | .describe => H.Keeps ((s.regs 10, 32) :: heapScratch s) s.mem t.mem

/-- The contract for the three functions, selected by the program counter. The
address of the category for stream errors is `kind`. -/
def failLibrary (H : Heap (Data p)) (kind : Word) : Library where
  ready s := ∃ k : FailService, s.pc = k.base ∧ AbiEntry p 4096 s ∧ k.needs H kind s
  reply s t := Back s t ∧ ∀ k : FailService, s.pc = k.base → k.effect H kind s t

variable {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word} {kind : Word}

/-- A call of `__cxa_allocate_exception` for an object of 32 bytes. -/
theorem leads_allocate (cover : lib.Covers (failLibrary H kind)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 10 = 32#64)
    (room : ∃ k, H.room m (k + 1)) :
    Leads p lib ⟨8746162#64, r, m⟩ (Handed H ⟨8746162#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 2 - 4096#64, 4096)] m heap 32 (q 10) ∧ q 10 ≠ 0#64) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨8746162#64, r, m⟩ ⟨.allocate, rfl,
    abi_entry link stack _, size, room⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant := effect .allocate rfl
  exact ⟨back, grant.keeps, grant, grant.nonzero⟩

/-- A call of `std::iostream_category()`. -/
theorem leads_category (cover : lib.Covers (failLibrary H kind)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) :
    Leads p lib ⟨8854692#64, r, m⟩ (Handed H ⟨8854692#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Quiet [(r 2 - 4096#64, 4096)] m heap ∧ q 10 = kind) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨8854692#64, r, m⟩ ⟨.category, rfl,
    abi_entry link stack _, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have quiet := effect .category rfl
  exact ⟨back, quiet.1.keeps, quiet⟩

/-- A call of the constructor. -/
theorem leads_describe (cover : lib.Covers (failLibrary H kind)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (needs : FailService.needs H kind ⟨8854808#64, r, m⟩ .describe) :
    Leads p lib ⟨8854808#64, r, m⟩ (Handed H ⟨8854808#64, r, m⟩
      [(r 10, 32), (r 2 - 4096#64, 4096)] fun _ _ => True) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨8854808#64, r, m⟩ ⟨.describe, rfl,
    abi_entry link stack _, needs⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  exact ⟨back, effect .describe rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Parse
