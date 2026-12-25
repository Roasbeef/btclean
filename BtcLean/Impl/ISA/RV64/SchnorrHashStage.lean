import BtcLean.Impl.ISA.RV64.HasherStage
import BtcLean.Impl.ISA.RV64.SchnorrHashFrame

/-!
  # The message while RV64 SignatureHashSchnorr runs

  The main hash context is at offset 120 of the frame. Each field reaches
  it either from a local copy or directly from one of the caller's
  objects.

  Checked claims:
  * A write from a local copy appends the bytes of the stored value.
  * A write from a caller range appends the bytes of that range.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE DisjointRead)
open Eval.WitnessHash (below)
open Hasher
open StackBlock (spots spotStore clearSpot)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

/-- The offset of the main hash context. -/
abbrev ctxAt : Word := 120#64

/-- The ranges changed while the message is written. These are the stack
below the frame, the local copies and the context. -/
def writing : List (Word × Nat) := [below, (28#64, 28), (ctxAt, 104)]

/-- The ranges changed while the message and the two local slots at the
bottom of the frame are written. -/
def working : List (Word × Nat) := (0#64, 16) :: writing

/-- The routine at a fixed offset with at most `k` bytes in its main
context. -/
structure At (sp : Word) (m : Memory) (g : Nat → Word) (bytes : List UInt8) (k : Nat)
    (off : Word) (t : State) : Prop
    extends Stage routine sp m (spots sp writing) ctxAt g bytes off t where
  /-- The bound on the message. -/
  size : bytes.length ≤ k

variable {p : Permissions} {sp off back o v src : Word} {m : Memory} {g g' : Nat → Word}
  {bytes x : List UInt8} {k n : Nat} {t : State} {post : State → Prop}

/-- The writer facts for the main context. -/
theorem main (env : Env routine p sp m) : Writer routine p sp ctxAt m (spots sp writing) :=
  env.writer (by decide) (by simp [writing]) (by simp [writing]) (by decide) (by decide)
    (by decide)

/-- The code and the stack block are intact at every stage. -/
theorem At.live (h : At sp m g bytes k off t) (env : Env routine p sp m) :
    Env routine p sp t.mem := env.within h.mem (by decide)

/-- A larger bound is also a bound. -/
theorem At.weaken {j : Nat} (h : At sp m g bytes k off t) (le : k ≤ j) :
    At sp m g bytes j off t := ⟨h.toStage, h.size.trans le⟩

/-- A stage is also a stage relative to its own memory. -/
theorem At.rebase (h : At sp m g bytes k off t) : At sp t.mem g bytes k off t :=
  ⟨⟨h.toPoint.rebase _, h.data⟩, h.size⟩

/-- A store to a local slot gives a stage relative to the new memory. -/
theorem At.stored {u : State} (h : At sp m g bytes k off t) (pc : u.pc = here + back)
    (top : u.regs 2 = sp) (kept : ∀ j ∈ CoreSha.saved, u.regs j = g' j)
    (mem : u.mem = storeLE 8 t.mem (sp + o) v) (fit : (o - 0#64).toNat + 8 ≤ 16) :
    At sp u.mem g' bytes k back u ∧ Changes (spots sp working) m u.mem := by
  have step := spotStore (sp := sp) (o := o) (n := 8) (r := (0#64, 16)) (os := [(0#64, 16)])
    (by simp) fit t.mem v
  rw [← mem] at step
  refine ⟨⟨⟨⟨pc, top, kept, Changes.refl⟩, ?_⟩, h.size⟩,
    (StackBlock.spots_mono h.mem fun r mem => List.mem_cons_of_mem _ mem).trans
      (StackBlock.spots_mono step (by simp))⟩
  exact h.data.changes step (clearSpot sp ctxAt 104 (by decide))

/-- A field is appended from its local copy. -/
theorem At.copied (h : At sp m g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp g' (storeLE n t.mem (sp + o) v)
      (sp + ctxAt) back u ∧ u.regs 11 = sp + o ∧ u.regs 12 = BitVec.ofNat 64 n))
    (val : argument (storeLE n t.mem (sp + o) v) (sp + o) (BitVec.ofNat 64 n) = x)
    (next : ∀ u, At sp m g' (bytes ++ x) (k + n) back u → Served p (library p) post u)
    (room : k + 4 < 2 ^ 64) (tiny : n ≤ 4 := by decide)
    (even : (routine.base + back).toNat % 2 = 0 := by decide)
    (inside : (o - 28#64).toNat + n ≤ 28 := by decide)
    (span : (o - below.1).toNat + n ≤ 4544 := by decide)
    (off1 : ∀ i : Fin n, 104 ≤ (o + BitVec.ofNat 64 i.val - ctxAt).toNat := by decide)
    (off2 : ∀ i : Fin n, 4096 ≤ (o + BitVec.ofNat 64 i.val - below.1).toNat := by decide) :
    Served p (library p) post t := by
  have len : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size : x.length = n := by rw [← val, argument, List.length_ofFn, len]
  have total := h.size
  refine h.write (main env) run (ts := spots sp [(28#64, 28)])
    (spotStore (r := (28#64, 28)) (by simp) inside _ _) (by simp [spots, writing])
    (clearSpot sp ctxAt 104 (by decide)) val (by rw [len]; exact env.load o n span)
    (by rw [len]; exact DisjointRead.atOffsets sp off1)
    (by rw [len]; exact DisjointRead.atOffsets sp off2) (by omega) even
    fun u next' _ => next u ⟨next', ?_⟩
  rw [List.length_append]
  omega

/-- A hash is appended from a caller range. -/
theorem At.direct (h : At sp m g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp g' t.mem (sp + ctxAt) back u ∧
      u.regs 11 = src ∧ u.regs 12 = 32#64))
    (source : Foreign routine p sp src 32) (val : argument m src 32#64 = x)
    (next : ∀ u, At sp m g' (bytes ++ x) (k + 32) back u → Served p (library p) post u)
    (room : k + 32 < 2 ^ 64) (even : (routine.base + back).toNat % 2 = 0 := by decide) :
    Served p (library p) post t := by
  have clear := source.2.clear (os := writing) (by decide)
  have size : x.length = 32 := by rw [← val, argument, List.length_ofFn]; rfl
  have total := h.size
  refine h.write (main env) run Changes.refl (ts := []) (by simp) (by simp [Clear])
    ((h.mem.argument clear).trans val) source.1
    (clear (sp + ctxAt, 104) (by simp [spots, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, writing])) (by omega) even
    fun u next' _ => next u ⟨next', ?_⟩
  rw [List.length_append]
  omega

/-- Take a state at a known offset apart. The first names are the point,
the environment and the state. Then come the registers, the memory, the
stack pointer, the live registers, the changes so far, the mapped code
and the access to it. -/
scoped macro "schnorr_open " h:ident env:ident t:ident " as " r:ident mem:ident top:ident
    kept:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $mem:ident⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace $top : $r 2 = _ := $top
     replace $kept : ∀ j ∈ CoreSha.saved, $r j = _ := $kept
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped here
       BtcLean.Impl.ISA.EvalImages.coreRV64SignatureHashSchnorr $mem := Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

end BtcLean.Impl.ISA.RV64.SchnorrHash
