import BtcLean.Impl.ISA.RV64.CacheInsertHeld

/-!
  # Copies between the frame and the table of Core's signature cache on RV64

  Checked claims:
  * memcpy copies an entry from the frame to the table or back.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open CoreSha (Service)
open CoreSpend (Calling CallSite)
open scoped CoreTap
open Eval.WitnessHash (codeAway saved_all)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots)
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard : Word}
  {base : Memory} {r f : Nat → Word} {t : State} {lib : Library} {post : State → Prop}
  {P : List UInt8 → Prop} {k i : Nat}

/-- A copy between the frame and a place of the table. -/
theorem copySlot (srv : Serves lib p T I) {back a b : Word} {g : Nat → Word} {m : Memory}
    {u : State} (w : World p frame.zone sp T I cell guard m)
    (call : Calling sp g m Service.copy.base back u) (link : back.toNat % 2 = 0)
    (dest : u.regs 10 = a) (source : u.regs 11 = b) (len : u.regs 12 = word 32) (lt : i < T.size)
    (o : Word) (inside : (o - frame.zone.1).toNat + 32 ≤ frame.zone.2)
    (above : ∀ j : Fin 32, low.2 ≤ (o + BitVec.ofNat 64 j.val - low.1).toNat)
    (way : a = T.slot i ∧ b = sp + o ∨ a = sp + o ∧ b = T.slot i)
    (k : ∀ v, CallSite sp g back v → Changes (spots sp [low] ++ [(a, 32)]) m v.mem →
      argument v.mem a 32#64 = argument m b 32#64 → Served p lib post v) :
    Served p lib post u := by
  have slot := w.slot lt
  have under : StackBlock.Within frame.zone [low] := by decide
  have gap : DisjointRead (sp + o) 32 (T.slot i) 32 :=
    slot.2.2.clear (os := [(o, 32)]) (by simpa [StackBlock.Within] using inside) (sp + o, 32)
      (by simp [spots])
  have below : DisjointRead (sp + low.1) low.2 (sp + o) 32 := .atOffsets _ above
  rcases way with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w.copy srv under call link dest source len (by decide)
      ⟨slot.2.1, away slot.2.2 under⟩ ⟨part w.read o 32 inside, below⟩ gap.flip
      fun v site keep copied _ => k v site keep copied
  · exact w.copy srv under call link dest source len (by decide)
      ⟨part w.write o 32 inside, below⟩ ⟨slot.1, away slot.2.2 under⟩ gap
      fun v site keep copied _ => k v site keep copied

end BtcLean.Impl.ISA.RV64.CacheInsert
