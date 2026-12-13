import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.ErrorValue
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # The empty-script test in the RV64 Go constructor

  The common frame starts at the new SP and includes
  the incoming argument spill slots. Every store is checked against
  this frame before fetching the next block.

  Checked claims:
  * A valid input index passes the signed bounds checks.
  * With sufficient stack and two empty scripts, execution reaches
    runtime.convT with error code 10, the linked message address and
    its length. The return link and caller state are still available.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp : Word}

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (frame : Framed m heap sp 296)
    (run : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap →
      Framed m heap sp 296 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "advance " image:ident safe:ident : tactic =>
  `(tactic|
    (apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current))

local macro "spill " stack:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩))

variable {i count : Nat}

/-- The constructor is about to box a three-word error, with the link
and both the current and saved caller state visible at the call site. -/
def Arguments (m : Memory) (r : Nat → Word) (sp : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64NewEngineBase + 192 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 136 ∧ Framed m s.mem sp 296 ∧
  readLE s.mem (sp + 0#64) 8 = r 1 ∧ readLE s.mem (sp + 136#64) 8 = 10 ∧
  readLE s.mem (sp + 144#64) 8 = 0x5ae763 ∧ readLE s.mem (sp + 152#64) 8 = 44

set_option maxHeartbeats 2400000 in
-- Checking the entire spill sequence and the final field reads exceeds the default budget.
/-- From the linked entry, two empty scripts reach the runtime with
the exact error type and payload. Each access is permitted. -/
theorem enter (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count 0)
    (pk : r 11 = 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NewEngineBase, r, m⟩ (Arguments m r sp) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  iterate 5
    spill stack write aligned
    advance mapped safe
  -- Check both bounds before dereferencing the selected input.
  rw [ite_eq_right (by exact fun h => (not_lt_of_ge e.nonneg) (of_decide_eq_true h))]
  rename_i image frame
  rv_block image
  refine ⟨e.size.1, ?_⟩
  rw [e.size.read frame]
  rw [ite_eq_right (by exact fun h => (not_le_of_gt e.lt) (of_decide_eq_true h))]
  rv_block image
  iterate 11
    spill stack write aligned
    advance mapped safe
  -- The pointer slice and the script header survive all argument spills.
  rename_i loaded filled
  refine ⟨e.data.1, ?_⟩
  rw [e.data.read filled]
  spill stack write aligned
  advance mapped safe
  rename_i first picked
  refine ⟨e.slot.1, ?_⟩
  rw [e.slot.read picked]
  refine ⟨e.ptr.1, ?_⟩
  rw [e.ptr.read picked]
  spill stack write aligned
  advance mapped safe
  rename_i second header
  refine ⟨e.capacity.1, ?_⟩
  rw [e.capacity.read header]
  spill stack write aligned
  advance mapped safe
  rename_i third before
  refine ⟨e.length.1, ?_⟩
  rw [e.length.read before]
  spill stack write aligned
  advance mapped safe
  -- The zero script lengths select the error path.
  rename_i ready full
  rv_block ready
  rw [ite_eq_right (by rw [pk]; decide)]
  rv_block ready
  iterate 3
    spill stack write aligned
    advance mapped safe
  rename_i final done
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, done, ?_⟩
  dsimp only
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and]
  decide

end BtcLean.Impl.ISA.RV64.NewEngine
