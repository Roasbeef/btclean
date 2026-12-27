import BtcLean.Impl.ISA.RV64.CacheHashed
import BtcLean.Impl.ISA.RV64.CoreAssumedExample

/-!
  # The contracts with the linked cache and hash functions fit together

  The callers of the signature cache see the memory without the table. The code
  of the cache and the hash functions work on the whole memory. Both use the
  small functions of the C library and of libgcc.

  Checked claims:
  * `tinyLibrary_behind`: these small functions answer both.
  * `hashedLibrary_assumed`: there are libraries with all contracts of
    `Assumed` and `CacheAssumed`, and the second one answers the calls of the
    first one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core (CacheImports CacheTable)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Secp256k1 (Point)
open CacheTables (Serves)
open Chain (byteLibrary)
open CoreSha256 (Helper helpers helpers_live)
open CoreSpend (Copied Data HeapService Other heapLibrary throwLibrary)

variable {q p : Permissions} {H : Heap (Data q)} {F : Flight H} {outer low : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {T : CacheTable}
  {I : CacheImports} {blank : Memory} {rs : List (Word × Nat)} {s t : State}
  {seat : Core.CacheSeat}

/-- The small functions of the C library and of libgcc. -/
def tinyLibrary (p : Permissions) : Library := (byteLibrary p).join (helpers p)

/-- Each call has a reply that meets both contracts. -/
theorem tinyLibrary_live (ready : (tinyLibrary p).ready s) : ∃ t, (tinyLibrary p).reply s t := by
  by_cases one : (helpers p).ready s
  · obtain ⟨t, reply⟩ := helpers_live one
    obtain ⟨-, j, pc, -⟩ := one
    refine ⟨t, fun _ => ⟨reply.1, fun at_ => small_copied j at_ pc (reply.2 j pc), fun at_ => ?_⟩,
      fun _ => reply⟩
    refine absurd (at_.symm.trans pc) ?_
    cases j <;> decide
  · obtain ⟨t, reply⟩ := Chain.byteLibrary_live p s (ready.resolve_right one)
    exact ⟨t, fun _ => reply, fun two => absurd two one⟩

/-- They have the contract of the C library. -/
theorem tinyLibrary_bytes : (tinyLibrary p).Covers (byteLibrary p) := fun _ ready =>
  ⟨.inl ready, tinyLibrary_live (.inl ready), fun _ both => both.1 ready⟩

/-- They have the contract that the hash functions use. -/
theorem tinyLibrary_helpers : (tinyLibrary p).Covers (helpers p) := fun _ ready =>
  ⟨.inr ready, tinyLibrary_live (.inr ready), fun _ both => both.2 ready⟩

/-- Each of them starts at a small entry. -/
theorem tinyLibrary_entry (ready : (tinyLibrary p).ready s) : s.pc ∈ smallEntries :=
  ready.elim byte_entry helper_entry

/-- A copy on the whole memory is a copy on the view. -/
private theorem concealed (blind : q.Blind rs) (needs : CoreSpend.Copying q s) (h : Copied s t) :
    Copied (hidden rs blank s) (hidden rs blank t) := by
  obtain ⟨source, target, -⟩ := needs
  refine ⟨h.1.hidden, fun j lt => ?_, h.2.2⟩
  exact (hide_changes _ (blind.writable _ (target.2 j lt))).trans
    ((h.2.1 j lt).trans (hide_changes _ (blind.readable _ (source.2 j lt))).symm)

/-- `memcpy` and `memset` answer a caller that sees only the view. -/
private theorem byte_behind (blind : q.Blind rs) (le : q.Within p)
    (ready : (byteLibrary q).ready (hidden rs blank s)) :
    (byteLibrary p).ready s ∧ ∀ t, (byteLibrary p).reply s t →
      (byteLibrary q).reply (hidden rs blank s) (hidden rs blank t) ∧
        q.Unwritten s.mem t.mem := by
  obtain ⟨entry, needs⟩ := ready
  have stack : Span q.writable (s.regs 2 - 4096) 4096 := entry.scratch.2
  refine ⟨⟨⟨entry.aligned, entry.link, entry.scratch.1.mono le.2.1, stack.mono le.2.2⟩, ?_⟩,
    fun t reply => ⟨⟨⟨reply.1.pc, reply.1.top, reply.1.kept⟩, fun at_ => ?_, fun at_ => ?_⟩, ?_⟩⟩
  · exact needs.imp (fun h => ⟨h.1, ⟨h.2.1.1.mono le.2.1, h.2.1.2.1.mono le.2.2, h.2.1.2.2⟩, h.2.2⟩)
      fun h => ⟨h.1, h.2.1.mono le.2.2, h.2.2⟩
  · rcases needs with ⟨-, needs, -⟩ | ⟨start, -⟩
    · exact concealed blind needs (reply.2.1 at_)
    · exact absurd (start.symm.trans at_) (by decide)
  · rcases needs with ⟨start, -⟩ | ⟨-, needs, -⟩
    · exact absurd (start.symm.trans at_) (by decide)
    · obtain ⟨changes, bytes, result⟩ := reply.2.2 at_
      exact ⟨changes.hidden, fun j lt =>
        (hide_changes _ (blind.writable _ (needs.2 j lt))).trans (bytes j lt), result⟩
  · rcases needs with ⟨at_, needs, -⟩ | ⟨at_, needs, -⟩
    · exact Wide.Frozen.changes (reply.2.1 at_).1 (List.forall_mem_cons.mpr
        ⟨needs.2.1, List.forall_mem_singleton.mpr stack⟩)
    · exact Wide.Frozen.changes (reply.2.2 at_).1 (List.forall_mem_cons.mpr
        ⟨needs, List.forall_mem_singleton.mpr stack⟩)

/-- So do `memcpy` with little stack and the byte swaps. -/
private theorem helper_behind (blind : q.Blind rs) (le : q.Within p)
    (ready : (helpers q).ready (hidden rs blank s)) :
    (helpers p).ready s ∧ ∀ t, (helpers p).reply s t →
      (helpers q).reply (hidden rs blank s) (hidden rs blank t) ∧ q.Unwritten s.mem t.mem := by
  obtain ⟨link, k, at_, needs⟩ := ready
  have same (t : State) (h : t.mem = s.mem) :
      (hidden rs blank t).mem = (hidden rs blank s).mem := by
    simp only [hidden, h]
  refine ⟨⟨link, k, at_, ?_⟩, fun t reply => ⟨⟨⟨reply.1.pc, reply.1.top, reply.1.kept⟩,
    fun j start => ?_⟩, ?_⟩⟩
  · cases k
    case copy =>
      obtain ⟨stack, source, target, rest⟩ := needs
      exact ⟨⟨⟨stack.aligned, stack.read.mono le.2.1⟩, stack.write.mono le.2.2⟩,
        source.mono le.2.1, target.mono le.2.2, rest⟩
    all_goals exact needs
  · obtain rfl := Helper.base_inj (at_.symm.trans start)
    have effect := reply.2 k at_
    cases k
    case copy =>
      obtain ⟨-, source, target, -⟩ := needs
      exact ⟨effect.1.hidden, fun j lt => (hide_changes _ (blind.writable _ (target.2 j lt))).trans
        ((effect.2.1 j lt).trans (hide_changes _ (blind.readable _ (source.2 j lt))).symm),
        effect.2.2⟩
    all_goals exact ⟨same t effect.1, effect.2⟩
  · have effect := reply.2 k at_
    cases k
    case copy => exact Wide.Frozen.changes effect.1 (List.forall_mem_cons.mpr
      ⟨needs.2.2.1, List.forall_mem_singleton.mpr needs.1.write⟩)
    all_goals exact fun x _ => congrFun effect.1 x

/-- The small functions on the whole memory answer a caller that sees only the view. -/
theorem tinyLibrary_behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (tinyLibrary q) (tinyLibrary p) := by
  intro s ready
  have admitted : (tinyLibrary p).ready s := ready.imp
    (fun one => (byte_behind blind le one).1) fun two => (helper_behind blind le two).1
  refine ⟨admitted, tinyLibrary_live admitted, fun t both => ⟨⟨fun one => ?_, fun two => ?_⟩, ?_⟩⟩
  · have ⟨here, allowed⟩ := byte_behind blind le one
    exact (allowed t (both.1 here)).1
  · have ⟨here, allowed⟩ := helper_behind blind le two
    exact (allowed t (both.2 here)).1
  · rcases ready with one | two
    · have ⟨here, allowed⟩ := byte_behind blind le one
      exact (allowed t (both.1 here)).2
    · have ⟨here, allowed⟩ := helper_behind blind le two
      exact (allowed t (both.2 here)).2

/-- The small functions get their calls and `lib` gets all others. -/
def hashedLibrary (p : Permissions) (lib : Library) : Library :=
  Library.patch (fun s => s.pc ∈ smallEntries) (tinyLibrary p) lib

private theorem elsewhere {lib part : Library} (cover : lib.Covers part)
    (out : ∀ s, part.ready s → s.pc ∉ smallEntries) : (hashedLibrary p lib).Covers part :=
  Library.patch_base cover out

private theorem nearby {lib part : Library} (cover : (tinyLibrary p).Covers part)
    (here : ∀ s, part.ready s → s.pc ∈ smallEntries) : (hashedLibrary p lib).Covers part := by
  intro s ready
  obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
  have in_ := here s ready
  exact ⟨.inl ⟨in_, admitted⟩, ⟨t, fun _ => reply, fun out => absurd in_ out⟩,
    fun t both => allowed t (both.1 in_)⟩

/-- It has all contracts of `Assumed`. -/
theorem hashedLibrary_assumed (raise : outer.Covers (throwLibrary H F))
    (functions : Outside q H outer encode pair) (keys : outer.Covers (XOnly.library q encode))
    (idle : ∀ r ∈ seat.idle, Span q.writable r.1 r.2) :
    Assumed q H F (hashedLibrary q outer) encode pair seat none where
  heap := by
    refine Library.patch_shared functions.heap fun s in_ ready => ?_
    obtain ⟨at_, only⟩ := heap_copy ready in_
    obtain ⟨k, pc, entry, needs⟩ := ready
    obtain rfl := only k pc
    have one : (byteLibrary q).ready s := ⟨entry, .inl ⟨at_, needs.1, needs.2⟩⟩
    refine ⟨.inl one, tinyLibrary_live (.inl one), fun t both => ?_⟩
    have reply := both.1 one
    refine ⟨reply.1, fun k pc => ?_⟩
    obtain rfl := only k pc
    exact reply.2.1 at_
  raise := elsewhere raise <| by
    rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  bytes := nearby tinyLibrary_bytes fun _ => byte_entry
  helpers := nearby tinyLibrary_helpers fun _ => helper_entry
  secp := elsewhere functions.secp <| by
    rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  keys := elsewhere keys <| by
    rintro s ⟨k, entry, -⟩
    rw [entry.pc]
    cases k <;> decide
  compare := elsewhere functions.compare fun s ready => ready.1 ▸ by decide
  guards := elsewhere functions.guards fun s ready => ready.1 ▸ by decide
  lookup := fun _ ready => ready.elim
  idle := idle

/-- It has all contracts of `CacheAssumed`. -/
theorem hashedLibrary_cache (srv : Serves low p T I)
    (apart : ∀ a ∈ [I.read, I.write, I.unlock], a ∉ smallEntries) :
    CacheAssumed p T I (hashedLibrary p low) where
  bytes := nearby tinyLibrary_bytes fun _ => byte_entry
  helpers := nearby tinyLibrary_helpers fun _ => helper_entry
  compare := elsewhere srv.compare fun s ready => ready.pc ▸ by decide
  locks := elsewhere srv.locks fun s ready => by
    rcases ready.pc with at_ | at_ | at_ <;> rw [at_] <;> exact apart _ (by simp)
  marks := elsewhere srv.marks fun s ready => by
    obtain ⟨k, one, at_, -⟩ := ready.entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl <;> rw [at_] <;> decide

/-- The functions on the whole memory still answer the callers. -/
theorem hashedLibrary_behind (blind : q.Blind rs) (le : q.Within p)
    (behind : Behind q rs blank outer low) :
    Behind q rs blank (hashedLibrary q outer) (hashedLibrary p low) :=
  behind_patch (fun _ => .rfl) (tinyLibrary_behind blind le) behind

/-- None of them starts at the entry of a caching verifier. -/
theorem hashedLibrary_other (other : Other outer) : Other (hashedLibrary q outer) := by
  have apart : CacheVerifyEcdsa.here ∉ smallEntries ∧ CacheVerifySchnorr.here ∉ smallEntries := by
    decide
  rintro s (⟨in_, -⟩ | ⟨-, ready⟩)
  · exact ⟨fun at_ => apart.1 (at_ ▸ in_), fun at_ => apart.2 (at_ ▸ in_)⟩
  · exact other s ready

end BtcLean.Impl.ISA.RV64.CoreScriptHash
