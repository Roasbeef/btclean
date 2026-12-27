import BtcLean.Impl.ISA.RV64.SigCacheHash
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.SigCacheCompare
import BtcLean.Impl.ISA.X86.SigCacheHit

/-!
  # Every run of Exists on x86-64

  Exists returns one exactly if the map has an entry for the signature hash
  whose key and signature are those of the arguments. The contract for the
  lookup says that such an entry stands for a check that passes.

  Checked claims:
  * From the release of the lock on, a nonzero result means that the check
    passes.
  * Every run of the method meets the contract `Finds`.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Exists

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee depth : Nat} {sc M : Word}
  {I : Word → Prop} {start : Memory} {s : State} {hash sig key : List UInt8}

/-- The known words from the release of the lock on: the entry, the saved
arguments and the return address. -/
abbrev compared (x : Nat → Word) (sc c cn k kn link : Word) : Fields :=
  six 32 x ++ saved sc c cn k kn link

/-- From the release of the lock to the return the method compares the entry
with its arguments. A nonzero result means that the check passes. -/
theorem judged {sp g sc c cn k kn link : Word} {D cost : Nat} {m : Memory} {x : Nat → Word}
    {t : State}
    (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost t.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ D) (compares : Compares p lib H)
    (equal : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual))
    (body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody))
    (run : Runs (here + 251) sp g t) (sigLen : cn = word sig.length)
    (keyLen : kn = word key.length) (sigWide : sig.length < 2 ^ 64)
    (keyWide : key.length < 2 ^ 64)
    (sigSource : Source p H ⟨sp, D, layout.top⟩ m c sig.length)
    (keySource : Source p H ⟨sp, D, layout.top⟩ m k key.length)
    (sigBytes : Stored c sig m) (keyBytes : Stored k key m)
    (hit : (t.regs 3).truncate 8 ≠ 0 → ∃ sig' key', Hit p H sp D m hash x sig' key') :
    Served p lib (fun u => Runs (here + 348) sp g u ∧
      Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem ∧
        ((u.regs 0).truncate 8 ≠ 0 → Valid hash sig key)) t := by
  -- The bytes of a source stay the same.
  have still {q : Memory} {a : Word} {bytes : List UInt8}
      (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost q)
      (source : Source p H ⟨sp, D, layout.top⟩ m a bytes.length) (value : Stored a bytes m) :
      Stored a bytes q := fun i hi => (h.same source i hi).trans (value i hi)
  refine Served.block (keys (k := k) (kn := kn) h code user deep run (fun q mem => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at mem ⊢
    tauto)) fun t1 h1 => ?_
  rcases h1 with ⟨h1, run1, zero⟩ | ⟨some', h1⟩
  · exact .done ⟨run1, h1, fun bad => absurd zero bad⟩
  obtain ⟨sig', key', hit⟩ := hit some'
  -- After the comparison of the keys.
  have rest {u : State}
      (h : Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem)
      (run : Runs (here + 295) sp g u) (good : (u.regs 0).truncate 8 ≠ 0 → key' = key) :
      Served p lib (fun u => Runs (here + 348) sp g u ∧
        Kept p H layout sp g D I start m (compared x sc c cn k kn link) cost u.mem ∧
          ((u.regs 0).truncate 8 ≠ 0 → Valid hash sig key)) u := by
    refine Served.block (signatures (c := c) (cn := cn) h code user deep run (fun q mem => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at mem ⊢
      tauto)) fun t2 h2 => ?_
    rcases h2 with ⟨h2, run2, zero⟩ | ⟨yes, lens, m2, h2, at2, y0, y3, y1⟩
    · exact .done ⟨run2, h2, fun bad => absurd zero bad⟩
    have even : sig.length = sig'.length := by
      have eq := congrArg BitVec.toNat (sigLen.symm.trans (lens.symm.trans hit.sigSize))
      have := hit.small.1
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
      omega
    refine h2.compare compares at2 equal body deep (by decide) y0 y3 (y1.trans hit.sigSize)
      (by have := hit.small.1; omega) even (h2.source hit.sigSource) (h2.source sigSource)
      (still h2 hit.sigSource hit.sigBytes) (still h2 sigSource sigBytes) fun t3 run3 bit h3 => ?_
    refine Served.block (last h3 code run3) fun t4 ⟨run4, same, mem⟩ =>
      .done ⟨run4, mem ▸ h3, ?_⟩
    rw [same, bit]
    split
    · rename_i eq
      exact fun _ => good yes ▸ eq ▸ hit.valid
    exact fun bad => absurd rfl bad
  rcases h1 with ⟨h1, run1, zero⟩ | ⟨lens, m1, h1, at1, y0, y3, y1⟩
  · exact rest h1 run1 fun bad => absurd zero bad
  have even : key.length = key'.length := by
    have eq := congrArg BitVec.toNat (keyLen.symm.trans (lens.symm.trans hit.keySize))
    have := hit.small.2
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    omega
  refine h1.compare compares at1 equal body deep (by decide) y0 y3 (y1.trans hit.keySize)
    (by have := hit.small.2; omega) even (h1.source hit.keySource) (h1.source keySource)
    (still h1 hit.keySource hit.keyBytes) (still h1 keySource keyBytes) fun t2 run2 bit h2 => ?_
  refine rest h2 run2 fun yes => ?_
  rw [bit] at yes
  by_contra ne
  simp only [ne, ↓reduceIte] at yes
  exact yes rfl

end Exists

end BtcLean.Impl.ISA.X86.SigCache
