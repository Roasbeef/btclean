import BtcLean.Impl.ISA.RV64.MultisigReturn
import BtcLean.Impl.ISA.RV64.MultisigScript
import BtcLean.Impl.ISA.RV64.ParseCall
import BtcLean.Impl.ISA.RV64.ParseEnv

/-!
  # The entries of the callees of btcd's RV64 opcodeCheckMultiSig

  For each key the opcode checks and parses the signature and the key, computes
  the signature hash and verifies the signature.

  Checked claims:
  * The facts of the opcode give the entry conditions of the encoding checks,
    of the two parsers and of the signature hash.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp src link : Word}
  {depth cap : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat} {flags : Script.Flags}
  {script code : List UInt8} {start m : Memory} {a : StackArea} {x : Item} {recs : List Word}
  {s : State}

/-- The code of the encoding checks is part of the linked code. -/
theorem parse_text {t : Word × Array (BitVec 8)} (mem : t ∈ SigParse.texts) : t ∈ texts :=
  List.mem_append_left _ (List.mem_append_right _ mem)

/-- The data of the encoding checks is part of the linked data. -/
theorem parse_data {t : Word × Array (BitVec 8)} (mem : t ∈ SigParse.data) : t ∈ datas :=
  List.mem_append_left _ (List.mem_append_right _ mem)

/-- The stack bound can be read. -/
theorem guard_seen (g : GoFrame p H a c.thread I start m) : Span (Seen p I) (c.thread + 16) 8 :=
  ⟨g.guard.2.1.1, fun i hi => ⟨g.guard.2.1.2 i hi, g.guard.2.2.2 i hi⟩⟩

/-- A constant is an input. -/
theorem constant_seen {t : Word × Array (BitVec 8)} (h : Constant p I start t) :
    Span (Seen p I) t.1 t.2.size := ⟨h.1.1, fun i hi => ⟨h.1.2 i hi, h.2.1.2 i hi⟩⟩

/-- The facts of the opcode for the encoding checks. -/
theorem Env.world (env : Env p S V I c cur index flags script start)
    (g : GoFrame p H a c.thread I start m) :
    SigParse.World p H a c.thread c.vm flags m where
  used := g.used
  guard := seen_input g (guard_seen g)
  bound := by rw [g.read g.guard.2.2]; exact g.bound
  mark := by rw [g.read g.guard.2.2]; exact g.mark
  barrier := ⟨seen_input g env.barrier.1,
    (g.read (env.barrier.1.mono fun _ h => h.2)).trans env.barrier.2⟩
  flags := by
    have read := env.engine.1.field 0 4 (by decide)
    have own := env.fixed.1.field 0 4 (by decide)
    rw [show c.vm + BitVec.ofNat 64 0 = c.vm from BitVec.add_zero _] at read own
    exact ⟨seen_input g ⟨read.1, fun i hi => ⟨read.2 i hi, own.2 i hi⟩⟩,
      (g.read own).trans env.flags⟩
  data t mem := by
    have h := env.data t (parse_data mem)
    exact ⟨seen_input g (constant_seen h), h.now g⟩
  loaded t mem := linked_now g (env.text t (parse_text mem))

/-- The permissions for the encoding checks. -/
theorem Env.site (env : Env p S V I c cur index flags script start)
    (g : GoFrame p H a c.thread I start m) : SigParse.Place p H a c.thread c.vm :=
  ⟨⟨g.aligned, g.guard.1, env.engine.2.2⟩, g.held, fun t mem => (env.text t (parse_text mem)).1⟩

/-- The entry of a parser of the secp256k1 package for an item of the stack. -/
theorem Env.parse (env : Env p S V I c cur index flags script start)
    (g : GoFrame p H ⟨sp, V.depth, 32⟩ c.thread I start s.mem)
    {f : Word × Array (BitVec 8)} (known : f ∈ SigParse.texts) (pc : s.pc = f.1)
    (back : s.regs 1 = link) (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) {ptr : Word} {bytes : List UInt8}
    (slice : s.regs 10 = ptr ∧ s.regs 11 = word bytes.length ∧ s.regs 12 = word cap)
    (caps : bytes.length ≤ cap ∧ cap < 2 ^ 63) (span : Span (Seen p I) ptr bytes.length)
    (stored : Deletion.Stored ptr bytes s.mem) (limit : bytes.length ≤ 520)
    (room : V.fee ≤ H.room s.mem) :
    Ecdsa.ParseEntry p H V ⟨sp, c.thread, link⟩ f bytes s where
  pc := pc
  back := back
  even := even
  stack := stack
  thread := thread
  aligned := g.aligned
  held := g.held
  used := g.used
  guard := ⟨g.guard.1, seen_input g (guard_seen g)⟩
  bound := by
    change (readLE s.mem (c.thread + 16) 8).toNat + V.depth ≤ sp.toNat
    rw [g.read g.guard.2.2]
    exact g.bound
  mark := by
    change H.marks → H.Marked p c.thread (readLE s.mem (c.thread + 16) 8).toNat
    rw [g.read g.guard.2.2]
    exact g.mark
  barrier := ⟨seen_input g env.barrier.1,
    (g.read (env.barrier.1.mono fun _ h => h.2)).trans env.barrier.2⟩
  code := ⟨(env.text f (parse_text known)).1, (env.text f (parse_text known)).now g⟩
  image x mem := by
    obtain ⟨seen, value⟩ := env.images.2 x mem
    exact ⟨⟨seen.1, g.off x seen.2, g.safe x seen.2⟩, (g.same x seen.2).trans value⟩
  bytesAt := by
    refine ⟨slice.2.1, ?_, ?_, ?_⟩
    · rw [slice.2.2, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact caps
    · rw [slice.1]
      exact seen_input g span
    rw [slice.1]
    exact stored
  limit := limit
  room := room

end BtcLean.Impl.ISA.RV64.Multisig
