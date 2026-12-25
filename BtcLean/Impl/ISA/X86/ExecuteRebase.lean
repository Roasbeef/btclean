import BtcLean.Impl.ISA.X86.ExecuteLoopEnv
import BtcLean.Impl.ISA.X86.ExecutePushItems
import BtcLean.Impl.ISA.X86.ExecutePushReady

/-!
  # Start the opcode loop from a later memory on x86-64

  The premises of the loop refer to a first memory and to a set of live
  addresses. After some steps, another part of the proof can start again
  from the current memory. It can also protect more addresses.

  Checked claims:
  * The premises hold for the later memory and the larger set, if the new
    addresses lie outside every range that the loop writes.
  * The loop state keeps its facts for the new memory.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {live J : Word → Prop} {m heap out : Memory}
  {old g fs vm pair main bp data cap ra index : Word} {bytes : List UInt8}

/-- The bytes that no step of the loop writes. -/
structure Quiet (old vm main x : Word) : Prop where
  /-- They lie outside the constructor's stack. -/
  clear : Clear old x 1
  /-- They lie outside the frame of the opcode handlers. -/
  frames : DisjointRead (dupBase (child old)) 148 x 1
  /-- They lie outside the engine. -/
  engine : DisjointRead vm 440 x 1
  /-- They lie outside the array of the main stack. -/
  items : DisjointRead main (24 * 1003) x 1

private theorem bytewise {a b : Word} {n k : Nat}
    (h : ∀ i, i < k → DisjointRead a n (b + BitVec.ofNat 64 i) 1) : DisjointRead a n b k :=
  fun i hi => by simpa using h i hi 0 Nat.one_pos

private theorem byte {a b : Word} {n k i : Nat} (h : DisjointRead a n b k) (hi : i < k) :
    DisjointRead a n (b + BitVec.ofNat 64 i) 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h i hi

private theorem single {live : Word → Prop} {x : Word} (h : live x) : Span live x 1 :=
  ⟨by have := x.isLt; omega, fun i hi => by obtain rfl : i = 0 := by omega
                                            simpa using h⟩

/-- A loaded image stays loaded. -/
theorem loaded_rebase {base : Word} {code : Array (BitVec 8)} {access : Prop}
    (h : Loaded live old m base code access) (kept : Preserved live old 296 m heap) :
    Loaded (fun x => live x ∨ J x) old heap base code access :=
  ⟨(h.after kept).1, h.2.1, h.2.2.1.mono fun _ => .inl, h.2.2.2⟩

/-- The larger set also misses a new object. -/
theorem allocated_wider {old ptr : Word} {n : Nat} (h : Allocated p live old ptr n)
    (apart : ∀ x, J x → DisjointRead ptr n x 1) :
    Allocated p (fun x => live x ∨ J x) old ptr n :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, fun i hi both => both.elim (h.1.2.2.2 i hi) fun j => by
    have := apart _ j 0 Nat.one_pos
    simp only [BitVec.add_zero] at this
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
    have := Nat.mod_le i (2 ^ 64)
    omega⟩, h.2⟩

/-- The premises of the loop hold for a later memory. -/
theorem LoopEnv.rebase (h : LoopEnv p live m old g vm pair main)
    (kept : Preserved live old 296 m heap) (quiet : ∀ x, J x → Quiet old vm main x)
    (script : ParseInput p live m old g data cap bytes) :
    LoopEnv p (fun x => live x ∨ J x) heap old g vm pair main where
  setup := {
    h.setup with
    engine := loaded_rebase h.setup.engine kept
    allocator := loaded_rebase h.setup.allocator kept
    engineType := loaded_rebase h.setup.engineType kept
    pairType := loaded_rebase h.setup.pairType kept
    protectedFlag := h.setup.protectedFlag.mono fun _ => .inl
    disabled := (kept _ _ h.setup.protectedFlag h.setup.separate).trans h.setup.disabled
    frame := h.setup.frame.mono fun _ => .inl }
  images := ⟨loaded_rebase h.images.wrapper kept, loaded_rebase h.images.loop kept,
    loaded_rebase h.images.method kept⟩
  parser := {
    h.parser with
    parser := loaded_rebase h.parser.parser kept
    next := loaded_rebase h.parser.next kept
    guard := h.parser.guard.mono fun _ => .inl
    room := by rw [kept _ _ h.parser.guard h.parser.apart]; exact h.parser.room
    pointer := h.parser.pointer.mono fun _ => .inl
    records := h.parser.records.mono fun _ => .inl
    hits := h.parser.hits.mono fun _ => .inl
    tables := h.parser.afterTables script.outside kept }
  code := ⟨loaded_rebase h.code.execute kept, loaded_rebase h.code.dispatch kept,
    loaded_rebase h.code.targets kept, h.code.table⟩
  targets := loaded_rebase h.targets kept
  held := ⟨allocated_wider h.held.engine fun x j => (quiet x j).engine, by
    have wide := allocated_wider (J := J) h.held.items fun x j => (quiet x j).items
    refine ⟨⟨wide.1.1, wide.1.2.1, wide.1.2.2.mono fun x no yes => no ?_⟩, wide.2⟩
    rcases yes with ((l | j) | e) | e
    · exact .inl (.inl (.inl l))
    · exact .inr j
    · exact .inl (.inl (.inr e))
    · exact .inl (.inr e)⟩
  clear := h.clear
  free := fun a n span outside => by
    have each : ∀ i, i < n → Clear old (a + BitVec.ofNat 64 i) 1 := fun i hi =>
      (span.2 i hi).elim (fun l => h.free _ _ (single l) (byte outside hi))
        fun j => (quiet _ j).clear
    refine ⟨outside, bytewise fun i hi => (each i hi).2.1, ?_⟩
    exact bytewise fun i hi => (each i hi).2.2
  outside := h.outside
  frame := { h.frame with
    outside := fun a n span outside => bytewise fun i hi =>
      (span.2 i hi).elim (fun l => h.frame.outside _ _ (single l) (byte outside hi))
        fun j => (quiet _ j).frames }

/-- The script is an input of the later run. -/
theorem script_rebase (h : ParseInput p live m old g data cap bytes)
    (kept : Preserved live old 296 m heap) :
    ParseInput p (fun x => live x ∨ J x) heap old g data cap bytes :=
  { h with
    backing := h.backing.mono fun _ => .inl
    contents := fun i hi => (kept.byte h.backing h.outside.1 hi).trans (h.contents i hi) }

/-- The loop state does not depend on the first memory. -/
theorem PushReady.rebase {pos k d : Nat} {ordinal count : Word} {t : State}
    (h : PushReady live m old fs vm main bp ra g data index bytes pos k d ordinal count t) :
    PushReady J t.mem old fs vm main bp ra g data index bytes pos k d ordinal count t :=
  { h with kept := fun _ _ _ _ => rfl }

/-- What a later run preserves is preserved from the first memory on. -/
theorem preserved_rebase (first : Preserved live old 296 m heap)
    (later : Preserved (fun x => live x ∨ J x) old 296 heap out) : Preserved live old 296 m out :=
  fun a n span away => (later a n (span.mono fun _ => .inl) away).trans (first a n span away)

end BtcLean.Impl.ISA.X86.Execute
