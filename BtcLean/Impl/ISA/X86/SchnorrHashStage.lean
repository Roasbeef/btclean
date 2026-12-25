import BtcLean.Impl.ISA.Core.Bip341.LocalCopy
import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.LegacyField
import BtcLean.Impl.ISA.X86.HasherStage
import BtcLean.Impl.ISA.X86.SchnorrHashFrame
import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # The message while x86-64 SignatureHashSchnorr runs

  The main hash context is at offset 144 of the frame. Each field reaches
  it either from a local copy or directly from one of the caller's
  objects. The routine has more live values than callee-saved registers,
  so it keeps some of them in local slots.

  Checked claims:
  * A write from a local copy appends the bytes of the stored value.
  * A write from a caller range appends the bytes of that range.
  * No call changes a local slot.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (below saved)
open Hasher
open StackBlock (spots spots_mono spotStore clearSpot)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

/-- The offset of the main hash context. -/
abbrev ctxAt : Word := 144#64

/-- The ranges changed by a write and its local copy. These are the stack
below the frame, the local copies and the context. -/
def writing : List (Word × Nat) := [below, (52#64, 28), (ctxAt, 104)]

/-- The local slots that hold live values. -/
def spilling : List (Word × Nat) := [(8#64, 8), (24#64, 24)]

/-- The ranges changed while the message is written. -/
def working : List (Word × Nat) := spilling ++ writing

/-- The routine at a fixed offset with at most `k` bytes in its main
context. The local slots have their values from the memory `l`. -/
structure At (sp fs : Word) (m l : Memory) (g : Nat → Word) (bytes : List UInt8) (k : Nat)
    (off : Word) (t : State) : Prop
    extends Stage routine sp fs m (spots sp working) ctxAt g bytes off t where
  /-- The bound on the message. -/
  size : bytes.length ≤ k
  /-- Only the ranges of a write differ from `l`. -/
  locals : Changes (spots sp writing) l t.mem

variable {p : Permissions} {sp fs off back o v src : Word} {m l tmp : Memory}
  {g g' : Nat → Word} {bytes x : List UInt8} {k n : Nat} {t : State} {post : State → Prop}
  {ts : List (Word × Nat)}

/-- The writer facts for the main context. -/
theorem main (env : Env routine p sp m) : Writer routine p sp ctxAt m (spots sp working) :=
  env.writer (by decide) (by simp [working, writing]) (by simp [working, writing]) (by decide)
    (by decide)

/-- Ranges of a write are ranges of the message part. -/
theorem widen {a b : Memory} (h : Changes (spots sp writing) a b) :
    Changes (spots sp working) a b :=
  spots_mono h fun _ mem => List.mem_append_right _ mem

/-- The code and the stack block are intact at every stage. -/
theorem At.live (h : At sp fs m l g bytes k off t) (env : Env routine p sp m) :
    Env routine p sp t.mem := env.within h.mem (by decide)

/-- A larger bound is also a bound. -/
theorem At.weaken {j : Nat} (h : At sp fs m l g bytes k off t) (le : k ≤ j) :
    At sp fs m l g bytes j off t := ⟨h.toStage, h.size.trans le, h.locals⟩

/-- A local slot reads as in the memory `l`. -/
theorem At.slot (h : At sp fs m l g bytes k off t)
    (gap : ∀ r ∈ writing, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat := by
      decide) : readLE t.mem (sp + o) n = readLE l (sp + o) n :=
  h.locals.read (clearSpot sp o n gap)

/-- A block without a call gives the next stage when it leaves the
context and the caller's memory alone. -/
theorem At.moved {u : State} (h : At sp fs m l g bytes k off t) (pt : Point routine sp fs t.mem
      (spots sp spilling) g' back u) : At sp fs m u.mem g' bytes k back u :=
  ⟨⟨⟨pt.pc, pt.top, pt.kept, pt.tls, pt.direction,
      h.mem.trans (spots_mono pt.mem fun _ mem => List.mem_append_left _ mem)⟩,
    h.data.changes pt.mem (clearSpot sp ctxAt 104 (by decide))⟩, h.size, Changes.refl⟩

/-- A block that changes no memory keeps the slots. -/
theorem At.same {u : State} (h : At sp fs m l g bytes k off t)
    (pt : Point routine sp fs t.mem [] g' back u) : At sp fs m l g' bytes k back u := by
  have eq : u.mem = t.mem := funext fun x => pt.mem x (by simp [Outside])
  exact ⟨⟨⟨pt.pc, pt.top, pt.kept, pt.tls, pt.direction, eq ▸ h.mem⟩, eq ▸ h.data⟩, h.size,
    eq ▸ h.locals⟩

/-- A field is appended from any range that the caller's stores leave
readable. -/
theorem At.fed {len : Word} {l' : Memory} (h : At sp fs m l g bytes k off t)
    (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp fs g' tmp (sp + ctxAt) back u ∧
      u.regs 6 = src ∧ u.regs 2 = len))
    (temps : Changes (spots sp ts) t.mem tmp) (sub : ∀ r ∈ ts, r ∈ working)
    (gap : ∀ r ∈ ts, ∀ i : Fin 104, r.2 ≤ (ctxAt + BitVec.ofNat 64 i.val - r.1).toNat)
    (slots : Changes (spots sp writing) l' tmp) (val : argument tmp src len = x)
    (read : UserSpan p.readable src len.toNat)
    (apart : DisjointRead (sp + ctxAt) 104 src len.toNat)
    (low : DisjointRead (sp + below.1) 4104 src len.toNat)
    (next : ∀ u, At sp fs m l' g' (bytes ++ x) (k + len.toNat) back u →
      Served p (library p) post u)
    (room : k + len.toNat < 2 ^ 64) (user : (routine.base + back).toNat < 2 ^ 47) :
    Served p (library p) post t := by
  have size : x.length = len.toNat := by rw [← val, argument, List.length_ofFn]
  have total := h.size
  refine h.write (main env) run temps ?_ (clearSpot sp ctxAt 104 gap) val read apart low
    (by omega) user fun u next' change => next u ⟨next', ?_, slots.trans (change.mono ?_)⟩
  · intro r mem
    obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨q, sub q own, rfl⟩
  · rw [List.length_append]
    omega
  · simp [spent, spots, writing]

/-- A field is appended from its local copy. -/
theorem At.copied (h : At sp fs m l g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp fs g' (storeLE n t.mem (sp + o) v)
      (sp + ctxAt) back u ∧ u.regs 6 = sp + o ∧ u.regs 2 = BitVec.ofNat 64 n))
    (val : argument (storeLE n t.mem (sp + o) v) (sp + o) (BitVec.ofNat 64 n) = x)
    (next : ∀ u, At sp fs m l g' (bytes ++ x) (k + n) back u → Served p (library p) post u)
    (room : k + 4 < 2 ^ 64) (tiny : n ≤ 4 := by decide)
    (user : (routine.base + back).toNat < 2 ^ 47 := by decide)
    (inside : (o - 52#64).toNat + n ≤ 28 := by decide)
    (span : (o - below.1).toNat + n ≤ 4528 := by decide)
    (off1 : ∀ i : Fin n, 104 ≤ (o + BitVec.ofNat 64 i.val - ctxAt).toNat := by decide)
    (off2 : ∀ i : Fin n, 4104 ≤ (o + BitVec.ofNat 64 i.val - below.1).toNat := by decide) :
    Served p (library p) post t := by
  have len : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have store := spotStore (sp := sp) (r := (52#64, 28)) (os := [(52#64, 28)]) (by simp) inside
    t.mem v
  refine h.fed env run store (by simp [working, writing]) (by decide)
    (h.locals.trans (spots_mono store (by simp [writing]))) val
    (by rw [len]; exact env.load o n span) (by rw [len]; exact DisjointRead.atOffsets sp off1)
    (by rw [len]; exact DisjointRead.atOffsets sp off2) (fun u hu => next u (len ▸ hu))
    (by omega) user

/-- A hash is appended from a caller range. -/
theorem At.direct (h : At sp fs m l g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp fs g' t.mem (sp + ctxAt) back u ∧
      u.regs 6 = src ∧ u.regs 2 = 32#64))
    (source : Foreign routine p sp src 32) (val : argument m src 32#64 = x)
    (next : ∀ u, At sp fs m l g' (bytes ++ x) (k + 32) back u → Served p (library p) post u)
    (room : k + 32 < 2 ^ 64) (user : (routine.base + back).toNat < 2 ^ 47 := by decide) :
    Served p (library p) post t := by
  have clear := source.2.clear (os := working) (by decide)
  exact h.fed env run (ts := []) Changes.refl (by simp) (by simp) h.locals
    ((h.mem.argument clear).trans val) source.1
    (clear (sp + ctxAt, 104) (by simp [spots, working, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, working, writing])) next room user

/-- A field is appended from its local copy by a block that also moves
values to their slots. -/
theorem At.spillCopied (h : At sp fs m l g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp fs g' (storeLE n tmp (sp + o) v)
      (sp + ctxAt) back u ∧ u.regs 6 = sp + o ∧ u.regs 2 = BitVec.ofNat 64 n))
    (change : Changes (spots sp spilling) t.mem tmp)
    (val : argument (storeLE n tmp (sp + o) v) (sp + o) (BitVec.ofNat 64 n) = x)
    (next : ∀ u, At sp fs m tmp g' (bytes ++ x) (k + n) back u → Served p (library p) post u)
    (room : k + 4 < 2 ^ 64) (tiny : n ≤ 4 := by decide)
    (user : (routine.base + back).toNat < 2 ^ 47 := by decide)
    (inside : (o - 52#64).toNat + n ≤ 28 := by decide)
    (span : (o - below.1).toNat + n ≤ 4528 := by decide)
    (off1 : ∀ i : Fin n, 104 ≤ (o + BitVec.ofNat 64 i.val - ctxAt).toNat := by decide)
    (off2 : ∀ i : Fin n, 4104 ≤ (o + BitVec.ofNat 64 i.val - below.1).toNat := by decide) :
    Served p (library p) post t := by
  have len : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have store := spotStore (sp := sp) (r := (52#64, 28)) (os := (52#64, 28) :: spilling)
    (by simp) inside tmp v
  have gap : ∀ r ∈ (52#64, 28) :: spilling, ∀ i : Fin 104,
      r.2 ≤ (ctxAt + BitVec.ofNat 64 i.val - r.1).toNat := by decide
  have moved : Changes (spots sp ((52#64, 28) :: spilling)) t.mem tmp :=
    spots_mono change fun _ mem => List.mem_cons_of_mem _ mem
  refine h.fed env run (moved.trans store) (by simp [working, writing, spilling]) gap
    (spotStore (r := (52#64, 28)) (by simp [writing]) inside tmp v) val
    (by rw [len]; exact env.load o n span) (by rw [len]; exact DisjointRead.atOffsets sp off1)
    (by rw [len]; exact DisjointRead.atOffsets sp off2) (fun u hu => next u (len ▸ hu))
    (by omega) user

/-- A hash is appended from a caller range by a block that also moves
values to their slots. -/
theorem At.spillDirect (h : At sp fs m l g bytes k off t) (env : Env routine p sp m)
    (run : CheckedArrives p t (fun u => Call routine .write sp fs g' tmp (sp + ctxAt) back u ∧
      u.regs 6 = src ∧ u.regs 2 = 32#64))
    (change : Changes (spots sp spilling) t.mem tmp)
    (source : Foreign routine p sp src 32) (val : argument m src 32#64 = x)
    (next : ∀ u, At sp fs m tmp g' (bytes ++ x) (k + 32) back u → Served p (library p) post u)
    (room : k + 32 < 2 ^ 64) (user : (routine.base + back).toNat < 2 ^ 47 := by decide) :
    Served p (library p) post t := by
  have clear := source.2.clear (os := working) (by decide)
  have all := h.mem.trans
    (spots_mono change (qs := working) fun _ mem => List.mem_append_left _ mem)
  exact h.fed env run change (fun _ mem => List.mem_append_left _ mem) (by decide) Changes.refl
    ((all.argument clear).trans val) source.1
    (clear (sp + ctxAt, 104) (by simp [spots, working, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, working, writing])) next room user

/-- A stored byte reads back as the low byte. -/
theorem load1 (m : Memory) (a w : Word) :
    readLE (storeLE 1 m a w) a 1 = (w.truncate 8).zeroExtend 64 := by
  simp [readLE, storeLE]

/-- Four stored bytes read back as the low half. -/
theorem load4 (m : Memory) (a w : Word) : readLE (storeLE 4 m a w) a 4 = resize false w := by
  apply Core.Legacy.Field.read4
  intro j hj
  have off : (a + word j - a).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [storeLE, off, ite_eq_left hj]

/-- The index and the version flag are moved to slots before a call. -/
def spilled (m : Memory) (sp x y : Word) : Memory :=
  storeLE 1 (storeLE 4 m (sp + 32#64) x) (sp + 28#64) y

/-- Only slots change. -/
theorem spilled_changes (m : Memory) (sp x y : Word) :
    Changes (spots sp spilling) m (spilled m sp x y) :=
  (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _).trans
    (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _)

/-- Both values read back, and the other slots are intact. -/
theorem spilled_slots (m : Memory) (sp x y : Word) :
    readLE (spilled m sp x y) (sp + 28#64) 1 = (y.truncate 8).zeroExtend 64 ∧
      readLE (spilled m sp x y) (sp + 32#64) 4 = resize false x ∧
      readLE (spilled m sp x y) (sp + 8#64) 8 = readLE m (sp + 8#64) 8 ∧
      readLE (spilled m sp x y) (sp + 27#64) 1 = readLE m (sp + 27#64) 1 ∧
      readLE (spilled m sp x y) (sp + 40#64) 1 = readLE m (sp + 40#64) 1 := by
  refine ⟨load1 _ _ _, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [spilled, DisjointRead.read_field, load4]

/-- The slots that stay the same after the header. They hold the address
of the main context, the output type and the hash type. -/
def Slots (l : Memory) (sp : Word) (kind : UInt8) : Prop :=
  readLE l (sp + 8#64) 8 = sp + ctxAt ∧ readLE l (sp + 27#64) 1 = Core.Bip341.scope kind ∧
    readLE l (sp + 40#64) 1 = Core.Bip341.wide kind

/-- They survive the move of the other two values. -/
theorem Slots.spill {kind : UInt8} {y : Word} (h : Slots l sp kind) :
    Slots (spilled l sp v y) sp kind := by
  obtain ⟨-, -, a, b, c⟩ := spilled_slots l sp v y
  exact ⟨a.trans h.1, b.trans h.2.1, c.trans h.2.2⟩

/-- Every stage reads them. -/
theorem At.slots {kind : UInt8} (h : At sp fs m l g bytes k off t) (s : Slots l sp kind) :
    Slots t.mem sp kind := ⟨h.slot.trans s.1, h.slot.trans s.2.1, h.slot.trans s.2.2⟩

/-- Take a state at a known offset apart. The first names are the point,
the environment and the state. Then come the registers, the memory, the
flags, the stack pointer, the live registers, the direction flag, the
changes so far, the mapped code and the access to it. -/
scoped macro "x86_open " h:ident env:ident t:ident " as " r:ident f:ident mem:ident top:ident
    kept:ident df:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $f:ident, $mem:ident, seg⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, tls, $df:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace tls : seg = _ := tls
     subst tls
     replace $top : $r 4 = _ := $top
     replace $kept : ∀ j ∈ saved, $r j = _ := $kept
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped here
       BtcLean.Impl.ISA.EvalImages.coreAMD64SignatureHashSchnorr $mem := Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

/-- Close a goal about the callee-saved registers from the ones before the
block. The facts rewrite the changed ones. -/
scoped macro "x86_kept " kept:ident " with " "["
    facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    (refine Eval.WitnessHash.saved_all.mpr ?_
     have live := Eval.WitnessHash.saved_all.mp $kept
     simp (config := { decide := true }) only [put_apply, ↓reduceIte, live, and_self, $facts,*]))

/-- Close a goal about a state that pushes the link and enters a service. -/
scoped macro "x86_call " env:ident top:ident kept:ident : tactic =>
  `(tactic|
    (try rw [$top:ident]
     exact ⟨Env.push $env, by dsimp only; decide, _, .refl,
       ⟨rfl, rfl, rfl, rfl, rfl, by x86_kept $kept with []⟩, rfl, rfl⟩))

end BtcLean.Impl.ISA.X86.SchnorrHash
