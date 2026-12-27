import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # The signature cache of an engine on RV64

  btcd's callers of CheckSignature keep a pointer to the signature cache among
  their inputs. A predicate says which caches a caller may hold. A cache that
  finds only checks that pass is one choice, and no cache is another.

  Each caller adds its own frame to the inputs of its callee, and the memory
  changes before the call. So a caller needs the predicate for more inputs and
  for later memories, and it hands the same fact down.

  Checked claims:
  * The fact stays true for more inputs and in every memory that keeps them.
  * An engine without a cache satisfies it for every predicate that allows none.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- The code of memmove and of the trampoline to it is linked. -/
def MoveCode (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove) ∧
    Linked p I start (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)

/-- The signature cache at `sc` is one that `C` allows for the inputs `I` with
the values of `start`. -/
structure Allowed (p : Permissions) (C : (Word → Prop) → Memory → Word → Prop)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop where
  /-- It also is one for more inputs, and in every memory that keeps the inputs. -/
  lasts : ∀ (J : Word → Prop) (heap : Memory), (∀ x, I x → J x) →
    (∀ x, I x → heap x = start x) → C J heap sc
  /-- With a cache the code of memmove is linked. -/
  move : sc ≠ 0 → MoveCode p I start

variable {p : Permissions} {C : (Word → Prop) → Memory → Word → Prop} {I J : Word → Prop}
  {start heap : Memory} {sc : Word}

/-- The cache at its own inputs. -/
theorem Allowed.here (h : Allowed p C I start sc) : C I start sc :=
  h.lasts I start (fun _ => id) fun _ _ => rfl

/-- The fact stays true while the inputs do, also with more inputs. -/
theorem Allowed.now (h : Allowed p C I start sc) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : Allowed p C J heap sc where
  lasts K later more kept := h.lasts K later (fun x i => more x (sub x i)) fun x i =>
    (kept x (sub x i)).trans (same x i)
  move nonzero := by
    have more {t : Word × Array (BitVec 8)} (code : Linked p I start t) : Linked p J heap t :=
      ⟨code.1, code.2.1.mono sub, fun i hi =>
        (same _ (code.2.1.2 i hi)).trans (code.2.2 i hi)⟩
    exact ⟨more (h.move nonzero).1, more (h.move nonzero).2⟩

/-- An engine without a cache. -/
theorem Allowed.none (bare : ∀ I m, C I m 0) (zero : sc = 0) : Allowed p C I start sc :=
  ⟨fun J heap _ _ => zero ▸ bare J heap, fun nonzero => absurd zero nonzero⟩

end BtcLean.Impl.ISA.RV64.SigCache
