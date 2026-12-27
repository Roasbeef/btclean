import BtcLean.Impl.ISA.Core.CacheMoving
import BtcLean.Impl.ISA.RV64.Blind
import BtcLean.Impl.ISA.RV64.CacheWorld

/-!
  # A signature cache that its callers do not see on RV64

  The program has the code and the table of the signature cache. The callers of
  the cache run with the permissions `q`, which include no byte of the table.
  The functions of the cache run with the permissions `p`.

  Checked claims:
  * What a caller reads is the same in the whole memory.
  * The cache survives each run of a caller and each call of the cache.
  * It meets the conditions of the functions of the cache at each call.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Core (CacheImports CacheTable)
open CoreSha (Service)
open ShaReply (argument)
open StackBlock (Away Foreign spots)

/-- The code and the table of the cache in the memory `m`. -/
structure Installed (q p : Permissions) (T : CacheTable) (I : CacheImports) (m : Memory) : Prop
    where
  /-- The callers do not see the table. -/
  blind : q.Blind T.regions
  /-- The functions of the cache may do what their callers may do. -/
  within : q.Within p
  /-- The code is mapped. -/
  linked : ∀ k : CacheTableCode, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The object refers to the table. -/
  fields : T.Fields m
  /-- The parts of the table fit together. -/
  layout : T.Layout
  /-- The table can be read and written. -/
  own : ∀ r ∈ T.regions, Span p.readable r.1 r.2 ∧ Span p.writable r.1 r.2
  /-- The global offset table is constant. It has the addresses of the lock
  functions and of a function of the thread library. -/
  imports : ∀ w ∈ [(coreRV64ReadLockGOT, I.read), (coreRV64WriteLockGOT, I.write),
      (coreRV64UnlockGOT, I.unlock), (coreRV64ThreadsGOT, I.threads)],
    Span p.readable w.1 8 ∧ (∀ i < 8, ¬p.writable (w.1 + BitVec.ofNat 64 i)) ∧
      readLE m w.1 8 = w.2
  /-- The lock functions have instruction addresses. -/
  even : I.read &&& ~~~1 = I.read ∧ I.write &&& ~~~1 = I.write ∧ I.unlock &&& ~~~1 = I.unlock

variable {q p : Permissions} {T : CacheTable} {I : CacheImports} {m heap blank : Memory}
  {a b sp cell : Word} {n : Nat} {z : Word × Nat} {rs : List (Word × Nat)}

/-- A range that the caller can read misses the table. -/
theorem Installed.clear (h : Installed q p T I m) (read : Span q.readable a n) :
    Clear T.regions a n := read.sees h.blind.readable

/-- A range that the caller reads is a caller range for the cache. -/
theorem Installed.area (h : Installed q p T I m) (own : Foreign q.readable z sp a n) :
    Foreign p.readable z sp a n := ⟨own.1.mono h.within.2.1, own.2⟩

/-- A word that the caller reads. -/
theorem Installed.load (h : Installed q p T I m) (read : Span q.readable a n) :
    readLE (hide T.regions blank m) a n = readLE m a n := hide_read (h.clear read)

/-- A slice that the caller reads. -/
theorem Installed.slice {len : Word} (h : Installed q p T I m)
    (read : Span q.readable a len.toNat) :
    argument (hide T.regions blank m) a len = argument m a len :=
  hide_changes.argument (h.clear read)

/-- The code that the caller can run. -/
theorem Installed.text {code : Array (BitVec 8)} (h : Installed q p T I m)
    (text : Mapped b code (hide T.regions blank m) ∧ TextAccess q b code.size) :
    Mapped b code m ∧ TextAccess p b code.size :=
  ⟨fun i lt => (hide_changes _ (h.blind.executable _ (text.2.2.2 i lt))).symm.trans (text.1 i lt),
    text.2.1, text.2.2.mono h.within.1⟩

/-- They are writable for the functions of the cache. -/
theorem Installed.writes (h : Installed q p T I m) : ∀ r ∈ T.moving, Span p.writable r.1 r.2 := by
  have inner (o : Word) (n : Nat) (fit : (o - 208#64).toNat + n ≤ 152) :
      Span p.writable (T.place + o) n :=
    part (z := (208#64, 152)) (h.own T.object (by simp)).2 o n fit
  simp only [CacheTable.moving, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨inner _ _ (by decide), inner _ _ (by decide), (h.own T.slotRange (by simp)).2,
    (h.own T.markRange (by simp)).2, (h.own T.epochRange (by simp)).2⟩

/-- A writable range of the caller misses the table. -/
theorem Installed.stack (h : Installed q p T I m) (write : Span q.writable a n) :
    ∀ r ∈ T.regions, DisjointRead a n r.1 r.2 := fun r mem =>
  DisjointRead.flip (write.sees h.blind.writable r mem)

/-- The cache survives changes of the table and of what its callers may
write. -/
theorem Installed.after (h : Installed q p T I m)
    (keep : ∀ x, ¬q.writable x → Outside T.moving x → heap x = m x) :
    Installed q p T I heap := by
  have still {x : Word} (no : ¬p.writable x) : heap x = m x := by
    refine keep x (fun yes => no (h.within.2.2 x yes)) fun r mem => ?_
    obtain ⟨s, own, part⟩ := CacheTable.moving_part r mem
    by_contra! lt
    have inside : (x - s.1).toNat < s.2 := part x lt
    have := (h.own s own).2.2 _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact no this
  exact { h with
    linked := fun k => ⟨fun i lt => (still (p.protectedCode _ ((h.linked k).2.2.2 i lt))).trans
      ((h.linked k).1 i lt), (h.linked k).2⟩
    fields := by
      refine h.fields.after (rs := [(T.place + 360#64, 2 ^ 64 - 152)]) h.layout ?_
        (.single fun i lt => by bv_omega)
      · intro x out
        have far := out _ (List.mem_append_left _ (List.mem_singleton_self _))
        refine keep x (fun yes => ?_) fun r mem => out r (List.mem_append_right _ mem)
        have away := h.blind.writable x yes T.object (by simp)
        dsimp only at far away
        bv_omega
    imports := fun w mem => by
      obtain ⟨read, no, at_⟩ := h.imports w mem
      exact ⟨read, no, (read_congr fun i lt => still (no i lt)).trans at_⟩ }

/-- The caller sees no change of the table. -/
theorem Installed.changes (h : Installed q p T I m) (keep : Changes (rs ++ T.moving) m heap)
    (own : ∀ r ∈ rs, Span q.writable r.1 r.2) :
    Installed q p T I heap ∧
      Changes rs (hide T.regions blank m) (hide T.regions blank heap) := by
  refine ⟨h.after fun x no out => keep x fun r mem => ?_,
    (keep.parts fun r mem => ?_ : Changes (rs ++ T.regions) m heap).concealed⟩
  · rcases List.mem_append.mp mem with mem | mem
    · by_contra! lt
      have := (own r mem).2 _ lt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact no this
    · exact out r mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact ⟨r, List.mem_append_left _ mem, .refl⟩
    · obtain ⟨s, inside, part⟩ := CacheTable.moving_part r mem
      exact ⟨s, List.mem_append_right _ inside, part⟩

/-- The cache survives a run of a caller. The table has the same entries. -/
theorem Installed.steady {P : List UInt8 → Prop} (h : Installed q p T I m)
    (same : q.Unwritten m heap) (sound : T.Sound P m) :
    Installed q p T I heap ∧ T.Sound P heap := by
  refine ⟨h.after fun x no _ => same x no, fun i lt => ?_⟩
  have fixed : argument heap (T.slot i) 32#64 = argument m (T.slot i) 32#64 := by
    unfold argument
    congr 1
    funext j
    refine congrArg _ (same _ fun yes => ?_)
    have out := h.blind.writable _ yes T.slotRange (by simp)
    have inside := CacheTable.slot_part h.layout lt _ (hits_offset (n := 32) j.isLt)
    exact absurd inside (Nat.not_lt.mpr out)
  rw [fixed]
  exact sound i lt

/-- The conditions of the functions of the cache at a call. The caller gives a
stack block and the words of the stack guard. -/
theorem Installed.world (h : Installed q p T I m) (aligned : sp.toNat % 16 = 0)
    (services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size)
    (read : Span q.readable (sp + z.1) z.2) (write : Span q.writable (sp + z.1) z.2)
    (got : Foreign q.readable z sp 0xd04a98 8) (gotEntry : readLE m 0xd04a98 8 = cell)
    (guard : Foreign q.readable z sp cell 8) (round : cell.toNat % 8 = 0) :
    World p z sp T I cell (readLE m cell 8) m := by
  have still {a : Word} {n : Nat} (gap : Clear T.regions a n) : Clear T.moving a n :=
    fun r mem i lt => CacheTable.moving_hidden (fun s own => gap s own i lt) r mem
  have import_ {a v : Word} (mem : (a, v) ∈ [(coreRV64ReadLockGOT, I.read),
      (coreRV64WriteLockGOT, I.write), (coreRV64UnlockGOT, I.unlock),
      (coreRV64ThreadsGOT, I.threads)]) : Constant p z sp T m a v := by
    obtain ⟨load, no, at_⟩ := h.imports _ mem
    have miss {b : Word} {n : Nat} (own : Span p.writable b n) : DisjointRead b n a 8 := by
      intro i lt
      by_contra! inside
      have hit := own.2 _ inside
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b, BitVec.sub_add_cancel] at hit
      exact no i lt hit
    refine ⟨⟨load, miss (write.mono h.within.2.2)⟩, still fun s own => miss (h.own s own).2, at_⟩
  exact {
    linked := h.linked
    services
    aligned
    read := read.mono h.within.2.1
    write := write.mono h.within.2.2
    fields := h.fields
    layout := h.layout
    own := fun r mem => ⟨(h.own r mem).1, (h.own r mem).2, h.stack write r mem⟩
    guardSlot := ⟨h.area got, still (h.clear got.1), gotEntry⟩
    guardCell := ⟨h.area guard, still (h.clear guard.1), rfl⟩
    round
    readSlot := import_ (by simp)
    writeSlot := import_ (by simp)
    unlockSlot := import_ (by simp)
    threadSlot := import_ (by simp)
    even := h.even }

end BtcLean.Impl.ISA.RV64.CacheTables
