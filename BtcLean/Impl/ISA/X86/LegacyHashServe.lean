import BtcLean.Impl.ISA.X86.WitnessHashStage

/-!
  # Calls to the hash services from the legacy serializer

  The serializer keeps loop state in its frame, and that state must
  survive each call. The rules here start at the service entry. They
  bound the changes from the memory just before the call.

  Checked claims:
  * A call changes only the hash context and the stack below the frame.
  * Write appends its source, and the CompactSize writer the count.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open WitnessHash
open CoreSha (Service library)
open Core.Sha (Buffered)
open Core.Bip143 (scriptLength scriptData outputBytes)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs back src len : Word} {tmp : Memory}
  {g : Nat → Word} {bytes input : List UInt8} {t u : State}
  {k : Service} {post : State → Prop}

/-- The offset of the hash context in the frame. -/
def mainAt : Word := 624#64

/-- The ranges that one call may change. -/
def quiet : List (Word × Nat) := [below, (mainAt, 104)]

/-- The hash context can be passed to every service. -/
theorem mainReceiver (env : Env p sp tmp) : Receiver p sp (sp + mainAt) :=
  ⟨env.load mainAt 104 (by decide), env.store mainAt 104 (by decide),
    DisjointRead.atOffsets sp (by decide)⟩

/-- A service entry reached from the frame is answered at the return
address. -/
theorem serveCall (call : Call k sp fs g tmp (sp + mainAt) back u)
    (df : u.directionFlag = false) (env : Env p sp tmp) (user : (here + back).toNat < 2 ^ 47)
    (kind : k ≠ .finalize) (needs : k.needs p u)
    (next : ∀ v, Point sp fs tmp (spots sp quiet) g back v → k.effect u v →
      Served p (library p) post v) :
    Served p (library p) post u := by
  have obj := mainReceiver env
  have low : (sp + below.1, below.2) ∈ spots sp quiet := by simp [spots, quiet]
  have pushed : Changes (spots sp quiet) tmp u.mem := call.mem ▸ linkIn sp _ tmp low
  have code := env.within pushed (by decide)
  have link : readLE u.mem (u.regs 4) 8 = here + back := by
    rw [call.top, call.mem, Scan.read_eight]
  have align : (sp - 8).toNat % 16 = 8 := by
    have := env.aligned
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 8 + sp.toNat) % 2 ^ 64 % 16 = 8
    omega
  have entry : CoreSha.Entry p u k := by
    refine ⟨call.pc, code.services k, by rw [call.top]; exact align, ?_, df, ?_, ?_⟩
    · exact ⟨by rw [call.top]; exact link_eq sp ▸ env.load 18446744073709551608#64 8 (by decide),
        by rw [link]; exact user⟩
    · rw [call.top, below_eq]
      exact ⟨env.load below.1 4096 (by decide), env.store below.1 4096 (by decide)⟩
    · unfold CoreSha.Below
      rw [call.top, below_eq, call.obj]
      exact ⟨obj.read, obj.write, obj.apart⟩
  have ready : (library p).ready u := ⟨k, entry, needs⟩
  refine .call ready (CoreSha.library_replies ready) fun v reply => ?_
  obtain ⟨ret, all⟩ := reply
  obtain ⟨delta, effect⟩ := all k call.pc
  refine next v ⟨ret.pc.trans link, ?_, fun j mem => (ret.kept j mem).trans (call.kept j mem),
    ret.tls.trans call.tls, ret.direction, pushed.trans ?_⟩ effect
  · rw [ret.top, call.top, BitVec.sub_add_cancel]
  · intro x gap
    refine delta x fun r mem => ?_
    rcases writes_in call kind (rs := spots sp quiet) (by simp [spots, quiet]) r mem with
      inside | rfl
    · exact gap r inside
    · exact (by decide : 4096 ≤ 4104).trans (gap _ low)

/-- The context keeps its message up to the service entry. -/
theorem call_data (call : Call k sp fs g tmp (sp + mainAt) back u)
    (data : Buffered tmp (sp + mainAt) bytes) : Buffered u.mem (u.regs 7) bytes := by
  rw [call.mem, call.obj]
  exact data.changes (linkIn (rs := [(sp + below.1, below.2)]) sp _ tmp (by simp))
    (Clear.single (DisjointRead.atOffsets sp (by decide)))

/-- Write appends the bytes at its source. -/
theorem serveWrite (call : Call .write sp fs g tmp (sp + mainAt) back u)
    (df : u.directionFlag = false) (env : Env p sp tmp) (user : (here + back).toNat < 2 ^ 47)
    (from_ : u.regs 6 = src) (size : u.regs 2 = len)
    (data : Buffered tmp (sp + mainAt) bytes) (arg : ShaReply.argument tmp src len = input)
    (read : UserSpan p.readable src len.toNat)
    (away : Clear (spots sp quiet) src len.toNat)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp fs tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  have low : DisjointRead (sp + below.1) 4104 src len.toNat :=
    away (sp + below.1, below.2) (by simp [spots, quiet])
  have ctx : DisjointRead (sp + mainAt) 104 src len.toNat :=
    away (sp + mainAt, 104) (by simp [spots, quiet])
  refine serveCall call df env user (by decide) ?_ fun v pt effect => ?_
  · change CoreSha.Source p u (u.regs 6) (u.regs 2).toNat
    rw [from_, size]
    exact ⟨read, by rw [call.obj]; exact ctx, below_gap call low⟩
  · obtain ⟨grow, -⟩ := effect
    have same : ShaReply.argument u.mem src len = input := by
      rw [call.mem, ← arg]
      exact Changes.argument (rs := [(sp + below.1, below.2)]) (linkIn sp _ tmp (by simp))
        (Clear.single low)
    rw [from_, size, same] at grow
    have := grow bytes (call_data call data) fits
    rw [call.obj] at this
    exact next v pt this

/-- The CompactSize writer appends the encoded count. -/
theorem serveCount (call : Call .count sp fs g tmp (sp + mainAt) back u)
    (df : u.directionFlag = false) (env : Env p sp tmp) (user : (here + back).toNat < 2 ^ 47)
    (from_ : u.regs 6 = src) (data : Buffered tmp (sp + mainAt) bytes)
    (arg : CompactSize.encode (UInt64.ofBitVec src) = input)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp fs tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  refine serveCall call df env user (by decide) trivial fun v pt effect => ?_
  have grow := effect
  simp only [Service.effect] at grow
  rw [from_, arg] at grow
  have := grow bytes (call_data call data) fits
  rw [call.obj] at this
  exact next v pt this

/-- The output serializer appends the amount and the script field of its
object. The object may lie in the frame. -/
theorem serveOutput {amount obj ptr : Word} {n : Nat}
    (call : Call .output sp fs g tmp (sp + mainAt) back u)
    (df : u.directionFlag = false) (env : Env p sp tmp) (user : (here + back).toNat < 2 ^ 47)
    (from_ : u.regs 6 = amount) (at_ : u.regs 2 = obj)
    (data : Buffered tmp (sp + mainAt) bytes) (arg : outputBytes tmp amount obj = input)
    (own : UserSpan p.readable obj 32) (ownAway : Clear (spots sp quiet) obj 32)
    (len : scriptLength tmp obj = n) (first : scriptData tmp obj = ptr) (small : n < 2 ^ 64)
    (text : UserSpan p.readable ptr n) (textAway : Clear (spots sp quiet) ptr n)
    (fits : bytes.length + input.length < 2 ^ 64)
    (next : ∀ v, Point sp fs tmp (spots sp quiet) g back v →
      Buffered v.mem (sp + mainAt) (bytes ++ input) → Served p (library p) post v) :
    Served p (library p) post u := by
  have pushed : Changes (spots sp quiet) tmp u.mem :=
    call.mem ▸ linkIn sp _ tmp (by simp [spots, quiet])
  have size : readLE u.mem (obj + 28) 4 = readLE tmp (obj + 28) 4 :=
    pushed.read fun r mem => (ownAway r mem).field 28 4 (by decide)
  have lead : readLE u.mem obj 8 = readLE tmp obj 8 :=
    pushed.read fun r mem => by simpa using (ownAway r mem).field 0 8 (by decide)
  have len1 : scriptLength u.mem obj = scriptLength tmp obj := by
    unfold scriptLength
    rw [size]
  have first1 : scriptData u.mem obj = scriptData tmp obj := by
    unfold scriptData
    rw [size, lead]
  have count : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have low {a : Word} {k : Nat} (away : Clear (spots sp quiet) a k) :
      DisjointRead (sp + below.1) 4104 a k := away (sp + below.1, below.2) (by simp [spots, quiet])
  have ctx {a : Word} {k : Nat} (away : Clear (spots sp quiet) a k) :
      DisjointRead (sp + mainAt) 104 a k := away (sp + mainAt, 104) (by simp [spots, quiet])
  refine serveCall call df env user (by decide) ?_ fun v pt effect => ?_
  · change CoreSha.Source p u (u.regs 2) 32 ∧
      CoreSha.Source p u (scriptData u.mem (u.regs 2)) (scriptLength u.mem (u.regs 2))
    rw [at_, len1, first1, len, first]
    unfold CoreSha.Source
    rw [call.obj]
    exact ⟨⟨own, ctx ownAway, below_gap call (low ownAway)⟩,
      ⟨text, ctx textAway, below_gap call (low textAway)⟩⟩
  · have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 7)
        (outputBytes u.mem (u.regs 6) (u.regs 2)) := effect
    have same : outputBytes u.mem amount obj = input := by
      rw [← arg]
      unfold outputBytes
      rw [len1, first1, len, first, pushed.argument (by rw [count]; exact textAway)]
    rw [from_, at_, same] at grow
    have := grow bytes (call_data call data) fits
    rw [call.obj] at this
    exact next v pt this

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
