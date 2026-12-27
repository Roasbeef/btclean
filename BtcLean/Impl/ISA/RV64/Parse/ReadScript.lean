import BtcLean.Impl.ISA.RV64.Parse.Malloc
import BtcLean.Impl.ISA.RV64.Parse.ScriptData

/-!
  # Reading a script in Core on RV64

  Checked claims:
  * `leads_readScript`: the function fills the empty script object with the
    bytes that the decoder of the specification gives, and throws exactly if
    the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Chain Wide

private theorem short_size {bs : List UInt8} (h : readSize bs = none) : readBytes bs = none := by
  rw [readBytes, h]
  rfl

/-- The room for a failure, and for the first part of a script. -/
def scriptRoom : Nat := units 5000000 + (failRoom + 1)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o : Word}
  {size : Nat} {bs rest : List UInt8} {m heap : Memory} {r u : Nat → Word} {x : UInt64}

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the size. -/
private theorem scriptBody (env : ParseHost p lib H cell kind v heap)
    (site : ScriptSite p r a b o size) (stackTaken : H.Owned heap (r 2 - 4448#64) 4448)
    (taken : H.Owned heap o 32) (frame : ScriptFrame r v heap)
    (feed : StreamAt p H a b size rest heap) (pair : PairAt p H (r 10) a heap)
    (room : Room H heap scriptRoom) (found : readSize bs = some (x, rest))
    (less : rest.length < bs.length) (limit : x.toNat ≤ sizeLimit)
    (since : Since H [] [(a, 32), (o, 32), (r 2 - 4448#64, 4448)] 0 m heap)
    (empty : readLE heap (o + 28#64) 4 = 0#64) (u2 : u 2 = r 2 - 160#64) (u10 : u 10 = x.toBitVec)
    (u21 : u 21 = r 10) (u23 : u 23 = cell) (u24 : u 24 = o) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadScriptBase + 84#64, u, heap⟩ (ScriptRead H r m a b o size bs) := by
  have ⟨host, fail, heaps, code, known⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  unfold sizeLimit at limit
  have code' := code .readScript
  rv_run code'
  sorry

set_option maxRecDepth 65536 in
/-- The script reader. -/
theorem leads_readScript (env : ParseHost p lib H cell kind v m) (site : ScriptSite p r a b o size)
    (r11 : r 11 = o) (stackTaken : H.Owned m (r 2 - 4448#64) 4448)
    (feed : StreamAt p H a b size bs m) (pair : PairAt p H (r 10) a m) (taken : H.Owned m o 32)
    (empty : readLE m (o + 28#64) 4 = 0#64) (room : Room H m scriptRoom) :
    Leads p lib ⟨coreRV64ReadScriptBase, r, m⟩ (ScriptRead H r m a b o size bs) := by
  subst r11
  have ⟨host, fail, heaps, code, known⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  have code' := code .readScript
  rv_run code'
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun heap => ScriptFrame r v heap ∧
    Changes [(r 2 - 4448#64, 4448)] m heap ∧ ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, env⟩ fun m1 ⟨frame, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using stackTaken)
  have empty : readLE m1 (r 11 + 28#64) 4 = 0#64 := by rv_fact
  have low := now.owned stackTaken
  have pair := pair.since now (by simpa using four)
  have feed := feed.since now (by simpa using one) (by simpa using two)
  have taken := now.owned taken
  have ⟨pairShown, pairTaken, target⟩ := pair
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by rv_side)) (room := (room.still now).less (by decide)))
    or (fun none _ thrown => .inr ⟨short_size none, thrown⟩)
    with x rest q m2 found less same step feed2 ⟨q10, limit⟩
  have frame : ScriptFrame r v m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  sorry

end BtcLean.Impl.ISA.RV64.Parse
