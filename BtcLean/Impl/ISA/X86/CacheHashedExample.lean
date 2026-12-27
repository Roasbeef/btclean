import BtcLean.Impl.ISA.X86.CacheHashed
import BtcLean.Impl.ISA.X86.HashedAssumedExample

/-!
  # The contracts with the linked cache and hash functions fit together on x86-64

  The callers of the signature cache see the memory without the table. The code
  of the cache and the hash functions work on the whole memory. Both use
  `memcpy` of the C library.

  Checked claims:
  * `helpers_behind`: one `memcpy` answers both.
  * `hashedLibrary_assumed`: there are libraries with all contracts of
    `Assumed` and `CacheAssumed`, and the second one answers the calls of the
    first one.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (CacheTable)
open BtcLean.Impl.ISA.EvalImages (coreAMD64MemcpyPLTBase)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Secp256k1 (Point)
open CacheTables (Serves)
open CheckSig (Other)
open CoreSha (stack_apart)
open CoreSha256 (helpers helpers_live)
open Wide (reads writes)

variable {q p : Permissions} {H : Heap (Data q)} {F : Flight H} {outer low : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {T : CacheTable}
  {blank : Memory} {rs : List (Word × Nat)} {s : State} {seat : Core.CacheSeat}

/-- `memcpy` with little stack answers each call that grants more stack. -/
theorem helpers_ready (at_ : s.pc = coreAMD64MemcpyPLTBase)
    (ready : (throwLibrary H F).ready s) : (helpers q).ready s := by
  obtain ⟨k, pc, entry, needs⟩ := ready
  obtain rfl : k = .copy := ThrowService.base_inj (pc.symm.trans at_)
  obtain ⟨source, target, gap, below, below'⟩ := needs
  have part : s.regs 4 - BitVec.ofNat 64 1024 =
      s.regs 4 - BitVec.ofNat 64 4096 + BitVec.ofNat 64 3072 := by
    generalize s.regs 4 = sp
    bv_omega
  refine ⟨at_, ⟨entry.aligned, entry.link, entry.direction, ?_, ?_⟩, source, target,
    stack_apart below 1024 (by decide), stack_apart below' 1024 (by decide), .of_reads gap⟩
  · exact part ▸ entry.scratch.1.field 3072 1024 (by decide)
  · exact part ▸ entry.scratch.2.field 3072 1024 (by decide)

/-- `memcpy` on the whole memory answers a caller that sees only the view. -/
theorem helpers_behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (helpers q) (helpers p) := by
  rintro s ⟨at_, entry, source, target, rest⟩
  have load {a : Word} {n : Nat} (h : UserSpan q.readable a n) := h.sees blind.readable
  have link : readLE (hide rs blank s.mem) (s.regs 4) 8 = readLE s.mem (s.regs 4) 8 :=
    hide_read (load entry.link.1)
  refine ⟨⟨at_, ⟨entry.aligned, ⟨entry.link.1.mono le.2.1, link ▸ entry.link.2⟩, entry.direction,
    entry.scratch.1.mono le.2.1, entry.scratch.2.mono le.2.2⟩, UserSpan.mono source le.2.1,
    UserSpan.mono target le.2.2, rest⟩, helpers_live p s, fun t reply => ?_⟩
  obtain ⟨back, changes, bytes, result⟩ := reply
  refine ⟨⟨⟨back.pc.trans link.symm, back.top, back.kept, back.tls, back.direction⟩,
    changes.hidden, fun j lt => ?_, result⟩, fun x no => changes x (outside_iff.mpr ?_)⟩
  · exact (hide_changes _ (blind.writable _ (target.2 j lt).2)).trans
      ((bytes j lt).trans (hide_changes _ (blind.readable _ (source.2 j lt).2)).symm)
  · have back (a : Word) : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine List.forall_mem_cons.mpr ⟨fun hit => no ?_, List.forall_mem_singleton.mpr fun hit =>
      no ?_⟩
    · exact back _ ▸ (target.2 _ hit).2
    · exact back _ ▸ (entry.scratch.2.2 _ hit).2

/-- `memcpy` gets its calls and `lib` gets all others. -/
def hashedLibrary (p : Permissions) (lib : Library) : Library :=
  Library.patch (fun s => s.pc = coreAMD64MemcpyPLTBase) (helpers p) lib

private theorem elsewhere {lib part : Library} (cover : lib.Covers part)
    (out : ∀ s, part.ready s → s.pc ≠ coreAMD64MemcpyPLTBase) :
    (hashedLibrary p lib).Covers part :=
  Library.patch_base cover out

private theorem copies {lib : Library} : (hashedLibrary p lib).Covers (helpers p) :=
  Library.patch_own (fun s _ => helpers_live p s) fun _ both => absurd both.1.1 both.2

/-- It has all contracts of `Assumed`. -/
theorem hashedLibrary_assumed (raise : outer.Covers (throwLibrary H F))
    (functions : Outside q H outer encode pair) (keys : outer.Covers (XOnly.library q encode))
    (idle : ∀ r ∈ seat.idle, UserSpan q.writable r.1 r.2) :
    Assumed q H F (hashedLibrary q outer) encode pair seat none where
  heap := elsewhere functions.heap <| by
    rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  raise := Library.patch_shared raise fun s at_ ready =>
    ⟨helpers_ready at_ ready, helpers_live q s, fun _ => small_copied at_⟩
  helpers := copies
  secp := elsewhere functions.secp <| by
    rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  keys := elsewhere keys <| by
    rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  compare := elsewhere functions.compare fun s ready => ready.1 ▸ by decide
  lookup := fun _ ready => ready.elim
  idle := idle

/-- It has all contracts of `CacheAssumed`. -/
theorem hashedLibrary_cache (srv : Serves low p T) : CacheAssumed p T (hashedLibrary p low) where
  helpers := copies
  locks := elsewhere srv.locks fun s ready => by
    obtain ⟨k, one, at_, -⟩ := ready.entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl <;> rw [at_] <;> decide

/-- The functions on the whole memory still answer the callers. -/
theorem hashedLibrary_behind (blind : q.Blind rs) (le : q.Within p)
    (behind : Behind q rs blank outer low) :
    Behind q rs blank (hashedLibrary q outer) (hashedLibrary p low) :=
  behind_patch (fun _ => .rfl) (helpers_behind blind le) behind

/-- None of them starts at the entry of a caching verifier. -/
theorem hashedLibrary_other (other : Other outer) : Other (hashedLibrary q outer) := by
  have apart : CacheVerifyEcdsa.here ≠ coreAMD64MemcpyPLTBase ∧
      CacheVerifySchnorr.here ≠ coreAMD64MemcpyPLTBase := by decide
  rintro s (⟨in_, -⟩ | ⟨-, ready⟩)
  · exact ⟨fun at_ => apart.1 (at_.symm.trans in_), fun at_ => apart.2 (at_.symm.trans in_)⟩
  · exact other s ready

end BtcLean.Impl.ISA.X86.ScriptHash
