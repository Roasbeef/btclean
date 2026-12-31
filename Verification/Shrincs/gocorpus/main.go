// Command shrincsdiff generates a deterministic differential corpus for the
// SHRINCS Go implementation (btcd PR 2707) so that it can be cross-checked
// against the Lean implementation.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/csv"
	"encoding/hex"
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strconv"

	"github.com/btcsuite/btcd/shrincs"
)

// rng is the single deterministic randomness source of the program.
var rng = rand.New(rand.NewChaCha8([32]byte{
	's', 'h', 'r', 'i', 'n', 'c', 's', '-', 'd', 'i', 'f', 'f',
}))

// randBytes returns n deterministic pseudo-random bytes.
func randBytes(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(rng.Uint32())
	}
	return b
}

// seedFor derives a 48-byte seed from a label.
func seedFor(label string) []byte {
	a := sha256.Sum256([]byte("shrincs-diff seed A " + label))
	b := sha256.Sum256([]byte("shrincs-diff seed B " + label))
	return append(a[:], b[:16]...)
}

// must panics on a non-nil error and otherwise returns v.
func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

// hx returns the lowercase hexadecimal encoding of b.
func hx(b []byte) string { return hex.EncodeToString(b) }

// clone returns a copy of b.
func clone(b []byte) []byte { return append([]byte(nil), b...) }

// The functions below reimplement the stateful primitives independently. They
// are used only to craft signatures at leaf positions that no key small
// enough to generate can reach.

func addr(height uint8, index uint64, typ uint8, w1, w2, w3 uint32) []byte {
	a := make([]byte, 22)
	a[0] = height
	binary.BigEndian.PutUint64(a[1:9], index)
	a[9] = typ
	binary.BigEndian.PutUint32(a[10:14], w1)
	binary.BigEndian.PutUint32(a[14:18], w2)
	binary.BigEndian.PutUint32(a[18:22], w3)
	return a
}

func th(pkSeed []byte, parts ...[]byte) []byte {
	h := sha256.New()
	h.Write(pkSeed)
	h.Write(make([]byte, 48))
	for _, p := range parts {
		h.Write(p)
	}
	return h.Sum(nil)[:16]
}

func base2b4(x []byte) []int {
	out := make([]int, 0, 2*len(x))
	for _, c := range x {
		out = append(out, int(c>>4), int(c&15))
	}
	return out
}

func chainC(x []byte, start, stop int, pkSeed []byte, h uint8, idx uint64,
	chain int) []byte {

	for j := start; j < stop; j++ {
		x = th(pkSeed, addr(h, idx, 16, 0, uint32(chain), uint32(j)), x)
	}
	return x
}

func leafWidth(depth int) int { return (min(depth, 32) + 7) / 8 }

// craftStateful builds a public key and a stateful signature that verify for
// a WOTS+C leaf at (height, index) with a random authentication path. The
// verifier does not know the tree structure, so the PRF tweak words are
// arbitrary. We use the balanced shape byte even for synthetic paths
// deeper than a balanced tree can have.
func craftStateful(height uint8, index uint64, msg, ctx []byte) (pk, sig []byte) {
	depth := 255 - int(height)
	pkSeed, skSeed, slRoot := randBytes(16), randBytes(16), randBytes(16)
	r := randBytes(16)

	w1 := uint32(1)<<24 | uint32(uint8(depth))<<16
	sks := make([][]byte, 32)
	var tips []byte
	for i := range 32 {
		sks[i] = th(pkSeed, addr(height, index, 21, w1, uint32(i), 0), skSeed)
		tips = append(tips, chainC(sks[i], 0, 15, pkSeed, height, index, i)...)
	}
	x := th(pkSeed, addr(height, index, 17, 0, 0, 0), tips)

	auth := randBytes(16 * depth)
	for level := 0; level < depth; level++ {
		anc := index >> level
		p := addr(height+uint8(level)+1, anc>>1, 18, 0, 0, 0)
		sib := auth[16*level : 16*level+16]
		if anc&1 == 0 {
			x = th(pkSeed, p, x, sib)
		} else {
			x = th(pkSeed, p, sib, x)
		}
	}
	sfRoot := x

	leaf := make([]byte, 9)
	leaf[0] = height
	binary.BigEndian.PutUint64(leaf[1:], index)
	bound := append([]byte{0, byte(len(ctx))}, ctx...)
	bound = append(bound, slRoot...)
	bound = append(bound, msg...)
	in := sha256.Sum256(concat(r, pkSeed, sfRoot, leaf, bound))
	digest := sha256.Sum256(concat(r, pkSeed, in[:], leaf))

	ga := addr(height, index, 22, 0, 0, 0)[:10]
	counter := -1
	var idxs []int
	for c := range 1 << 16 {
		cb := []byte{byte(c >> 8), byte(c)}
		hg := th(pkSeed, ga, digest[:], make([]byte, 8), cb)
		v := base2b4(hg)
		s := 0
		for _, e := range v {
			s += e
		}
		if s == 240 {
			counter, idxs = c, v
			break
		}
	}
	if counter < 0 {
		panic("grind exhausted")
	}

	w := leafWidth(depth)
	var ib [8]byte
	binary.BigEndian.PutUint64(ib[:], index)
	sig = append([]byte{height}, r...)
	sig = append(sig, ib[8-w:]...)
	sig = append(sig, byte(counter>>8), byte(counter))
	for i := range 32 {
		sig = append(sig, chainC(sks[i], 0, idxs[i], pkSeed, height, index, i)...)
	}
	sig = append(sig, auth...)
	pk = concat(pkSeed, slRoot, sfRoot)
	return pk, sig
}

func concat(parts ...[]byte) []byte {
	var b []byte
	for _, p := range parts {
		b = append(b, p...)
	}
	return b
}

// The functions below build the verify corpus.

type base struct {
	name     string
	pk       []byte
	msg, ctx []byte
	sig      []byte
}

type vcase struct {
	name         string
	pk, msg, ctx []byte
	sig          []byte
	valid        bool
}

var vcases []vcase

func goVerify(pk, msg, ctx, sig []byte) bool {
	p, err := shrincs.ParsePublicKey(pk)
	if err != nil {
		return false
	}
	return shrincs.Verify(msg, sig, ctx, p)
}

func add(name string, pk, msg, ctx, sig []byte) {
	vcases = append(vcases, vcase{
		name: name, pk: clone(pk), msg: clone(msg), ctx: clone(ctx),
		sig: clone(sig), valid: goVerify(pk, msg, ctx, sig),
	})
}

func flipBit(b []byte, byteIdx int, bit uint) []byte {
	c := clone(b)
	c[byteIdx] ^= 1 << bit
	return c
}

// region names a byte range [start, end) of a signature.
type region struct {
	name       string
	start, end int
}

func flipRegion(b base, r region) {
	if r.end <= r.start {
		return
	}
	add(fmt.Sprintf("%s/flip_%s_first", b.name, r.name), b.pk, b.msg, b.ctx,
		flipBit(b.sig, r.start, 7))
	add(fmt.Sprintf("%s/flip_%s_last", b.name, r.name), b.pk, b.msg, b.ctx,
		flipBit(b.sig, r.end-1, 0))
	pos := r.start + rng.IntN(r.end-r.start)
	bit := uint(rng.IntN(8))
	add(fmt.Sprintf("%s/flip_%s_byte%d_bit%d", b.name, r.name, pos, bit),
		b.pk, b.msg, b.ctx, flipBit(b.sig, pos, bit))
}

func commonMutations(b base, extraIndicators []byte) {
	add(b.name+"/valid", b.pk, b.msg, b.ctx, b.sig)

	// Change the signature's length.
	add(b.name+"/trunc1", b.pk, b.msg, b.ctx, b.sig[:len(b.sig)-1])
	add(b.name+"/trunc16", b.pk, b.msg, b.ctx, b.sig[:len(b.sig)-16])
	add(b.name+"/ext1_zero", b.pk, b.msg, b.ctx, append(clone(b.sig), 0))
	add(b.name+"/ext1_ff", b.pk, b.msg, b.ctx, append(clone(b.sig), 0xff))
	add(b.name+"/ext16_zero", b.pk, b.msg, b.ctx,
		append(clone(b.sig), make([]byte, 16)...))
	add(b.name+"/empty_sig", b.pk, b.msg, b.ctx, nil)
	add(b.name+"/indicator_only", b.pk, b.msg, b.ctx, b.sig[:1])

	// Replace the indicator byte.
	h := b.sig[0]
	seen := map[byte]bool{}
	inds := append([]byte{
		0, 1, 127, 128, 190, 191, 192, 222, 223, 224, 254, 255, h - 1, h + 1,
	}, extraIndicators...)
	for _, v := range inds {
		if v == h || seen[v] {
			continue
		}
		seen[v] = true
		s := clone(b.sig)
		s[0] = v
		add(fmt.Sprintf("%s/indicator_%d", b.name, v), b.pk, b.msg, b.ctx, s)
	}

	// Change the message and the context.
	add(b.name+"/msg_append", b.pk, append(clone(b.msg), 0x00), b.ctx, b.sig)
	if len(b.msg) > 0 {
		add(b.name+"/msg_flip", b.pk, flipBit(b.msg, 0, 0), b.ctx, b.sig)
		add(b.name+"/msg_empty", b.pk, []byte{}, b.ctx, b.sig)
	} else {
		add(b.name+"/msg_one_zero", b.pk, []byte{0}, b.ctx, b.sig)
	}
	add(b.name+"/ctx_append", b.pk, b.msg, append(clone(b.ctx), 0x00), b.sig)
	if len(b.ctx) > 0 {
		add(b.name+"/ctx_flip", b.pk, b.msg, flipBit(b.ctx, len(b.ctx)-1, 0), b.sig)
		add(b.name+"/ctx_len0", b.pk, b.msg, []byte{}, b.sig)
	}
	if len(b.ctx) != 255 {
		add(b.name+"/ctx_len255", b.pk, b.msg, bytes.Repeat([]byte{0xab}, 255), b.sig)
	}
	// Move the context into the message, since the 0x00||len||ctx framing
	// must matter.
	if len(b.ctx) > 0 {
		add(b.name+"/ctx_moved_to_msg", b.pk, append(clone(b.ctx), b.msg...), []byte{}, b.sig)
	}

	// Change the public key's fields.
	add(b.name+"/pk_seed_flip", flipBit(b.pk, 0, 0), b.msg, b.ctx, b.sig)
	for _, f := range []struct {
		name string
		off  int
	}{{"pk_seed_flip_last", 15}, {"pk_slroot_flip", 16}, {"pk_slroot_flip_last", 31},
		{"pk_sfroot_flip", 32}, {"pk_sfroot_flip_last", 47}} {
		add(b.name+"/"+f.name, flipBit(b.pk, f.off, 3), b.msg, b.ctx, b.sig)
	}
	add(b.name+"/pk_swap_roots", concat(b.pk[:16], b.pk[32:48], b.pk[16:32]),
		b.msg, b.ctx, b.sig)
}

func statefulMutations(b base) {
	h := b.sig[0]
	depth := 255 - int(h)
	w := leafWidth(depth)
	idxStart := 17
	ctrStart := 17 + w
	chainsStart := ctrStart + 2
	authStart := chainsStart + 512
	if authStart+16*depth != len(b.sig) {
		panic(b.name + ": bad stateful layout")
	}
	commonMutations(b, nil)

	for _, r := range []region{
		{"indicator", 0, 1}, {"R", 1, 17}, {"leafindex", idxStart, ctrStart},
		{"counter", ctrStart, chainsStart}, {"chains", chainsStart, authStart},
		{"chain0", chainsStart, chainsStart + 16},
		{"chain31", authStart - 16, authStart},
		{"auth", authStart, len(b.sig)},
		{"auth_first", authStart, authStart + 16},
		{"auth_last", len(b.sig) - 16, len(b.sig)},
	} {
		flipRegion(b, r)
	}

	// Replace the leaf index.
	var ib [8]byte
	copy(ib[8-w:], b.sig[idxStart:ctrStart])
	index := binary.BigEndian.Uint64(ib[:])
	setIndex := func(label string, v uint64) {
		if v == index {
			return
		}
		var nb [8]byte
		binary.BigEndian.PutUint64(nb[:], v)
		s := clone(b.sig)
		copy(s[idxStart:ctrStart], nb[8-w:])
		add(b.name+"/index_"+label, b.pk, b.msg, b.ctx, s)
	}
	widthMax := uint64(1)<<(8*w) - 1
	if depth < 32 {
		oor := uint64(1) << depth
		if oor <= widthMax {
			setIndex("2^depth", oor)
		}
		if oor+1 <= widthMax {
			setIndex("2^depth+1", oor+1)
		}
		setIndex(fmt.Sprintf("2^depth-1_%d", oor-1), oor-1)
	}
	setIndex("widthmax", widthMax)
	setIndex("xor1", index^1)
	if index != 0 {
		setIndex("zero", 0)
	}
	setIndex("plus1_mod", (index+1)&(uint64(1)<<min(depth, 32)-1))
	setIndex("top_bit", index^(uint64(1)<<(8*w-1)))

	// The previous draft zero-extended the index up to eight bytes.
	if depth > 32 {
		extra := (min(depth, 64)+7)/8 - w
		old := concat(b.sig[:idxStart], make([]byte, extra), b.sig[idxStart:])
		add(b.name+"/index_previous_draft", b.pk, b.msg, b.ctx, old)
	}

	// Re-encode the index with a wrong width.
	wider := concat(b.sig[:idxStart], []byte{0}, b.sig[idxStart:])
	add(b.name+"/index_width_plus1", b.pk, b.msg, b.ctx, wider)
	wider8 := concat(b.sig[:idxStart], []byte{0, 0, 0, 0, 0, 0, 0}, b.sig[idxStart:])
	add(b.name+"/index_width_plus7", b.pk, b.msg, b.ctx, wider8)
	narrower := concat(b.sig[:idxStart], b.sig[idxStart+1:])
	add(b.name+"/index_width_minus1", b.pk, b.msg, b.ctx, narrower)
	// Wider index while dropping one auth node keeps the FXMSS length
	// consistent with a different indicator only, so it must still fail.
	add(b.name+"/index_width_plus1_drop_last_byte", b.pk, b.msg, b.ctx,
		wider[:len(wider)-1])

	// Replace the grinding counter.
	c := binary.BigEndian.Uint16(b.sig[ctrStart:])
	seenCtr := map[uint16]bool{c: true}
	for _, v := range []uint16{c + 1, c - 1, 0, 0xffff, c ^ 0x8000} {
		if seenCtr[v] {
			continue
		}
		seenCtr[v] = true
		s := clone(b.sig)
		binary.BigEndian.PutUint16(s[ctrStart:], v)
		add(fmt.Sprintf("%s/counter_%d", b.name, v), b.pk, b.msg, b.ctx, s)
	}

	// Indicator moved by one with the signature length adjusted to match,
	// so only the semantic checks can reject it.
	if depth > 1 {
		// Go one level shallower by dropping the last auth node.
		s := clone(b.sig[:len(b.sig)-16])
		s[0] = h + 1
		if leafWidth(depth-1) == w {
			add(b.name+"/shallower_len_consistent", b.pk, b.msg, b.ctx, s)
		}
	}
	if depth < 255 {
		s := append(clone(b.sig), make([]byte, 16)...)
		s[0] = h - 1
		if leafWidth(depth+1) == w {
			add(b.name+"/deeper_len_consistent", b.pk, b.msg, b.ctx, s)
		}
	}

	// Swap the first two chains.
	s := clone(b.sig)
	copy(s[chainsStart:chainsStart+16], b.sig[chainsStart+16:chainsStart+32])
	copy(s[chainsStart+16:chainsStart+32], b.sig[chainsStart:chainsStart+16])
	add(b.name+"/swap_chain0_chain1", b.pk, b.msg, b.ctx, s)
}

func statelessMutations(b base) {
	if len(b.sig) != shrincs.StatelessSignatureSize {
		panic("bad stateless size")
	}
	commonMutations(b, nil)

	const (
		forsStart = 17
		forsSize  = 16 * 10 * 14
		htStart   = forsStart + forsSize
		layerSize = 35*16 + 9*16
	)
	regions := []region{
		{"indicator", 0, 1}, {"R", 1, 17},
		{"fors", forsStart, htStart},
		{"fors_tree0_sk", forsStart, forsStart + 16},
		{"fors_tree0_auth", forsStart + 16, forsStart + 14*16},
		{"fors_tree9", forsStart + 9*14*16, htStart},
		{"hypertree", htStart, len(b.sig)},
	}
	for l := range 5 {
		ls := htStart + l*layerSize
		regions = append(regions,
			region{fmt.Sprintf("ht_layer%d_wots", l), ls, ls + 35*16},
			region{fmt.Sprintf("ht_layer%d_auth", l), ls + 35*16, ls + layerSize})
	}
	for _, r := range regions {
		flipRegion(b, r)
	}
	// Swap the first two FORS trees.
	s := clone(b.sig)
	copy(s[forsStart:forsStart+224], b.sig[forsStart+224:forsStart+448])
	copy(s[forsStart+224:forsStart+448], b.sig[forsStart:forsStart+224])
	add(b.name+"/swap_fors_tree0_tree1", b.pk, b.msg, b.ctx, s)
	// Put a stateless body under a stateful indicator.
	for _, v := range []byte{0, 191, 254} {
		s := clone(b.sig)
		s[0] = v
		add(fmt.Sprintf("%s/stateless_body_indicator_%d", b.name, v),
			b.pk, b.msg, b.ctx, s)
	}
}

type keySpec struct {
	label string
	s     shrincs.Structure
}

var keyCache = map[string]*shrincs.PrivateKey{}

func key(label string, shape shrincs.Shape, depth uint8) *shrincs.PrivateKey {
	id := fmt.Sprintf("%s/%d/%d", label, shape, depth)
	if k, ok := keyCache[id]; ok {
		return k
	}
	layout := must(shrincs.Structure{Shape: shape, Depth: depth}.Tree())
	k := must(shrincs.GenerateKey(seedFor(id), layout))
	keyCache[id] = k
	return k
}

func sname(shape shrincs.Shape, depth uint8) string {
	if shape == shrincs.ShapeBalanced {
		return fmt.Sprintf("B%d", depth)
	}
	return fmt.Sprintf("U%d", depth)
}

func buildVerifyCorpus() {
	var bases []base

	type sfSpec struct {
		shape shrincs.Shape
		depth uint8
		ctrs  []uint64
	}
	U, B := shrincs.ShapeUnbalanced, shrincs.ShapeBalanced
	specs := []sfSpec{
		{U, 1, []uint64{0, 1}},
		{U, 3, []uint64{0, 1, 2, 3}},
		{U, 8, []uint64{0, 7, 8}},
		{U, 70, []uint64{0, 8, 30, 31, 32, 63, 70}},
		{U, 255, []uint64{0, 7, 64, 254, 255}},
		{B, 1, []uint64{0, 1}},
		{B, 3, []uint64{0, 5, 7}},
		{B, 8, []uint64{0, 200, 255}},
		{B, 9, []uint64{300, 511}},
	}
	for _, sp := range specs {
		k := key("verify", sp.shape, sp.depth)
		pk := k.PubKey().Serialize()
		for i, ctr := range sp.ctrs {
			msg := randBytes(rng.IntN(40))
			ctx := randBytes(rng.IntN(12))
			if i == 0 {
				ctx = nil
			}
			sig := must(k.Sign(msg, ctx, shrincs.WithStateCounter(ctr)))
			if sig[0] == shrincs.FXMSSHeight {
				panic("expected stateful")
			}
			bases = append(bases, base{
				name: fmt.Sprintf("sf_%s_ctr%d", sname(sp.shape, sp.depth), ctr),
				pk:   pk, msg: msg, ctx: ctx, sig: sig,
			})
		}
	}
	// Sign a stateful signature with the longest context.
	{
		k := key("verify", B, 3)
		ctx := bytes.Repeat([]byte{0x5a}, 255)
		msg := []byte("max ctx")
		bases = append(bases, base{"sf_B3_ctr2_ctx255", k.PubKey().Serialize(),
			msg, ctx, must(k.Sign(msg, ctx, shrincs.WithStateCounter(2)))})
	}

	// Crafted stateful signatures at leaf positions no affordable key
	// reaches. The verifier never sees the tree structure.
	crafts := []struct {
		label string
		depth int
		index uint64
	}{
		{"d1_i1", 1, 1},
		{"d8_i255", 8, 255},
		{"d9_i256", 9, 256},
		{"d24_imax", 24, 1<<24 - 1},
		{"d25_imax", 25, 1<<25 - 1},
		{"d31_imax", 31, 1<<31 - 1},
		{"d32_i0", 32, 0},
		{"d32_i2^31", 32, 1 << 31},
		{"d32_imax", 32, math.MaxUint32},
		{"d33_imax", 33, math.MaxUint32},
		{"d56_imax", 56, math.MaxUint32},
		{"d57_imax", 57, math.MaxUint32},
		{"d63_imax", 63, math.MaxUint32},
		{"d64_i0", 64, 0},
		{"d64_i2^31", 64, 1 << 31},
		{"d64_imax", 64, math.MaxUint32},
		{"d65_imax", 65, math.MaxUint32},
		{"d200_i12345", 200, 12345},
		{"d255_imax", 255, math.MaxUint32},
		{"d255_i1", 255, 1},
	}
	for _, c := range crafts {
		msg := randBytes(8 + rng.IntN(8))
		ctx := randBytes(rng.IntN(5))
		pk, sig := craftStateful(uint8(255-c.depth), c.index, msg, ctx)
		bases = append(bases, base{"crafted_" + c.label, pk, msg, ctx, sig})
	}

	// Add stateless signatures.
	{
		k := key("verify", U, 0)
		msg := []byte("stateless U0")
		bases = append(bases, base{"sl_U0_det", k.PubKey().Serialize(), msg, nil,
			must(k.Sign(msg, nil, shrincs.WithStateCounter(0)))})
	}
	{
		k := key("verify", B, 0)
		msg := randBytes(33)
		ctx := []byte("ctx")
		var aux [16]byte
		copy(aux[:], randBytes(16))
		bases = append(bases, base{"sl_B0_hedged", k.PubKey().Serialize(), msg, ctx,
			must(k.Sign(msg, ctx, shrincs.WithAuxRand(aux)))})
	}
	{
		k := key("verify", U, 3)
		msg := []byte("beyond last leaf")
		bases = append(bases, base{"sl_U3_ctr4_fallback", k.PubKey().Serialize(), msg, nil,
			must(k.Sign(msg, nil, shrincs.WithStateCounter(4)))})
	}
	{
		k := key("verify", B, 8)
		msg := []byte{}
		ctx := bytes.Repeat([]byte{0xc3}, 255)
		bases = append(bases, base{"sl_B8_ctx255_emptymsg", k.PubKey().Serialize(), msg, ctx,
			must(k.Sign(msg, ctx, shrincs.WithStateCounter(256)))})
	}

	for _, b := range bases {
		if !goVerify(b.pk, b.msg, b.ctx, b.sig) {
			panic(b.name + " does not verify")
		}
		if b.sig[0] == shrincs.FXMSSHeight {
			statelessMutations(b)
		} else {
			statefulMutations(b)
		}
	}

	// Add cross-key and cross-path cases.
	k1 := key("verify", U, 3)
	k2 := key("verify", B, 3)
	msg := []byte("cross")
	s1 := must(k1.Sign(msg, nil, shrincs.WithStateCounter(0)))
	add("cross/U3_sig_under_B3_key", k2.PubKey().Serialize(), msg, nil, s1)
	// Two keys from the same seed with different structures share pk_seed
	// and sl_root.
	ka := must(shrincs.GenerateKey(seedFor("same"), shrincs.Unbalanced(2)))
	kb := must(shrincs.GenerateKey(seedFor("same"), must(shrincs.Balanced(2))))
	sa := must(ka.Sign(msg, nil, shrincs.WithStateCounter(1)))
	add("cross/sameseed_U2_sig_valid", ka.PubKey().Serialize(), msg, nil, sa)
	add("cross/sameseed_U2_sig_under_B2", kb.PubKey().Serialize(), msg, nil, sa)
	sl := must(ka.Sign(msg, nil))
	add("cross/sameseed_U2_stateless_valid", ka.PubKey().Serialize(), msg, nil, sl)
	add("cross/sameseed_U2_stateless_under_B2", kb.PubKey().Serialize(), msg, nil, sl)

	// Add public keys of the wrong length, which Go's ParsePublicKey rejects
	// before Verify can run, and degenerate signatures.
	good := bases[0]
	for _, n := range []int{0, 47, 49} {
		pk := make([]byte, n)
		copy(pk, good.pk)
		add(fmt.Sprintf("pklen%d/%s", n, good.name), pk, good.msg, good.ctx, good.sig)
	}
	for _, sig := range [][]byte{{0}, {254}, {255}, {255, 0}, make([]byte, 548),
		make([]byte, shrincs.StatelessSignatureSize)} {
		add(fmt.Sprintf("degenerate/len%d_first%d", len(sig), sig[0]), good.pk,
			good.msg, good.ctx, sig)
	}
	// Add all-zero signatures at the exact size bounds.
	for _, l := range []int{shrincs.StatefulSignatureSizeMin - 1, shrincs.StatefulSignatureSizeMin,
		shrincs.StatefulSignatureSizeMax, shrincs.StatefulSignatureSizeMax + 1} {
		for _, ind := range []byte{0, 254} {
			s := make([]byte, l)
			s[0] = ind
			add(fmt.Sprintf("bounds/len%d_ind%d", l, ind), good.pk, good.msg, good.ctx, s)
		}
	}
}

func writeCSV(path string, header []string, rows [][]string) {
	f := must(os.Create(path))
	w := csv.NewWriter(f)
	must(0, w.Write(header))
	for _, r := range rows {
		must(0, w.Write(r))
	}
	w.Flush()
	must(0, w.Error())
	must(0, f.Close())
}

func b01(v bool) string {
	if v {
		return "1"
	}
	return "0"
}

// The functions below build the sign corpus.

type signSpec struct {
	name    string
	label   string
	shape   shrincs.Shape
	depth   uint8
	msg     []byte
	ctx     []byte
	optRand []byte
	ctr     *uint64
}

func u(v uint64) *uint64 { return &v }

func buildSignCorpus() [][]string {
	U, B := shrincs.ShapeUnbalanced, shrincs.ShapeBalanced
	var specs []signSpec
	addS := func(name, label string, shape shrincs.Shape, depth uint8, ctr *uint64,
		ctx, optRand []byte) {

		specs = append(specs, signSpec{name, label, shape, depth,
			randBytes(rng.IntN(64)), ctx, optRand, ctr})
	}
	// Add stateful cases over varied shapes, depths, counters, contexts and
	// seeds.
	type sh struct {
		shape shrincs.Shape
		depth uint8
		ctrs  []uint64
	}
	shapes := []sh{
		{U, 1, []uint64{0, 1}},
		{U, 2, []uint64{0, 1, 2}},
		{U, 5, []uint64{0, 3, 5}},
		{U, 8, []uint64{0, 7, 8}},
		{U, 9, []uint64{8, 9}},
		{U, 3, []uint64{0, 1, 2, 3}},
		{U, 16, []uint64{0, 15, 16}},
		{U, 128, []uint64{0, 127, 128}},
		{B, 3, []uint64{0, 6}},
		{B, 5, []uint64{31}},
		{B, 6, []uint64{0, 63}},
		{U, 64, []uint64{0, 63, 64}},
		{U, 70, []uint64{1, 69, 70}},
		{U, 255, []uint64{0, 7, 8, 23, 24, 30, 31, 32, 63, 64, 128, 254, 255}},
		{B, 1, []uint64{0, 1}},
		{B, 2, []uint64{0, 1, 2, 3}},
		{B, 4, []uint64{0, 9, 15}},
		{B, 7, []uint64{127}},
		{B, 8, []uint64{0, 128, 255}},
		{B, 9, []uint64{256, 511}},
		{B, 10, []uint64{1023}},
	}
	i := 0
	for _, s := range shapes {
		for _, c := range s.ctrs {
			var ctx []byte
			switch i % 4 {
			case 1:
				ctx = randBytes(1 + rng.IntN(20))
			case 2:
				ctx = bytes.Repeat([]byte{byte(i)}, 255)
			case 3:
				ctx = []byte{}
			}
			var opt []byte
			if i%5 == 0 {
				opt = randBytes(16) // The stateful path ignores it.
			}
			addS(fmt.Sprintf("sf %s ctr %d", sname(s.shape, s.depth), c),
				fmt.Sprintf("sign%d", i%3), s.shape, s.depth, u(c), ctx, opt)
			i++
		}
	}
	// Add stateless cases: counters beyond the last leaf, depth zero and an
	// absent counter.
	addS("sl U3 ctr 4 beyond last", "sign0", U, 3, u(4), nil, nil)
	addS("sl B2 ctr maxuint64 beyond last", "sign1", B, 2, u(math.MaxUint64), []byte("c"), nil)
	addS("sl B0 ctr 0 depth zero", "sign2", B, 0, u(0), nil, randBytes(16))
	addS("sl U1 no ctr hedged ctx255", "sign0", U, 1, nil, bytes.Repeat([]byte{7}, 255),
		randBytes(16))

	var rows [][]string
	for _, sp := range specs {
		k := key(sp.label, sp.shape, sp.depth)
		var opts []shrincs.SignOption
		if sp.ctr != nil {
			opts = append(opts, shrincs.WithStateCounter(*sp.ctr))
		}
		if sp.optRand != nil {
			var a [16]byte
			copy(a[:], sp.optRand)
			opts = append(opts, shrincs.WithAuxRand(a))
		}
		sig := must(k.Sign(sp.msg, sp.ctx, opts...))
		if !shrincs.Verify(sp.msg, sig, sp.ctx, k.PubKey()) {
			panic("sign case does not verify: " + sp.name)
		}
		ctrStr := ""
		if sp.ctr != nil {
			ctrStr = strconv.FormatUint(*sp.ctr, 10)
		}
		rows = append(rows, []string{sp.name, hx(k.Serialize()), hx(k.PubKey().Serialize()),
			hx(sp.msg), hx(sp.ctx), hx(sp.optRand), ctrStr, hx(sig)})
	}
	return rows
}

// The function below builds the keygen corpus.

func buildKeygenCorpus() [][]string {
	U, B := shrincs.ShapeUnbalanced, shrincs.ShapeBalanced
	structs := []struct {
		shape shrincs.Shape
		depth uint8
	}{
		{U, 0}, {U, 1}, {U, 2}, {U, 7}, {U, 8}, {U, 31}, {U, 32}, {U, 33},
		{U, 63}, {U, 64}, {U, 65}, {U, 128}, {U, 254}, {U, 255},
		{B, 0}, {B, 1}, {B, 2}, {B, 5}, {B, 7}, {B, 8}, {B, 9}, {B, 10}, {B, 12},
	}
	var rows [][]string
	for i, s := range structs {
		seed := randBytes(48)
		if i == 0 {
			seed = make([]byte, 48)
		}
		layout := must(shrincs.Structure{Shape: s.shape, Depth: s.depth}.Tree())
		k := must(shrincs.GenerateKey(seed, layout))
		rows = append(rows, []string{hx(seed), hx([]byte{byte(s.shape), s.depth}),
			hx(k.Serialize()), hx(k.PubKey().Serialize())})
	}
	return rows
}

// probes prints the behaviour of the Go API on inputs outside the corpus
// format: invalid structures, bad lengths and long contexts.
func probes() {
	fmt.Println("== probes ==")
	// Validate the large balanced layouts without building their trees.
	for _, pair := range [][2]byte{
		{2, 0}, {3, 1}, {255, 0}, {0, 0}, {0, 1}, {0, 255},
		{1, 0}, {1, 1}, {1, 8}, {1, 31}, {1, 32}, {1, 33},
		{1, 63}, {1, 64}, {1, 65}, {1, 255},
	} {
		s := shrincs.Structure{Shape: shrincs.Shape(pair[0]), Depth: pair[1]}
		layout, err := s.Tree()
		b := make([]byte, shrincs.PrivateKeySize)
		copy(b[64:66], pair[:])
		_, parseErr := shrincs.ParsePrivateKey(b)
		fmt.Printf("structure %x: Tree err=%v ParsePrivateKey err=%v\n", pair, err, parseErr)
		if err == nil {
			m, ok := layout.MaxStateCounter()
			fmt.Printf("MaxStateCounter %x = %d %v\n", pair, m, ok)
		}
	}
	for _, n := range []int{0, 47, 49} {
		_, err := shrincs.GenerateKey(make([]byte, n), shrincs.Tree{})
		_, err2 := shrincs.ParsePublicKey(make([]byte, n))
		_, err3 := shrincs.ParsePrivateKey(make([]byte, n+34))
		fmt.Printf("len %d: GenerateKey seed err=%v ParsePublicKey err=%v ParsePrivateKey(len %d) err=%v\n",
			n, err, err2, n+34, err3)
	}
	k := key("verify", shrincs.ShapeUnbalanced, 3)
	_, err := k.Sign([]byte("m"), make([]byte, 256), shrincs.WithStateCounter(0))
	fmt.Printf("Sign ctx 256: err=%v\n", err)
	s1 := must(k.Sign(nil, nil, shrincs.WithStateCounter(1)))
	s2 := must(k.Sign([]byte{}, []byte{}, shrincs.WithStateCounter(1)))
	fmt.Printf("Sign nil vs empty msg/ctx equal: %v\n", bytes.Equal(s1, s2))
	fmt.Printf("Verify nil msg/ctx on empty-signed sig: %v\n", shrincs.Verify(nil, s2, nil, k.PubKey()))
	fmt.Printf("Verify ctx 256 (stateful sig): %v\n",
		shrincs.Verify(nil, s2, make([]byte, 256), k.PubKey()))
	// Check that the last of repeated options wins.
	sA := must(k.Sign([]byte("x"), nil, shrincs.WithStateCounter(0), shrincs.WithStateCounter(2)))
	sB := must(k.Sign([]byte("x"), nil, shrincs.WithStateCounter(2)))
	fmt.Printf("repeated WithStateCounter: last wins=%v\n", bytes.Equal(sA, sB))
	func() {
		defer func() { fmt.Printf("Verify nil pk panics: %v\n", recover() != nil) }()
		shrincs.Verify(nil, s2, nil, nil)
	}()
}

func main() {
	outDir := "out"
	if len(os.Args) > 1 {
		outDir = os.Args[1]
	}
	if len(os.Args) > 2 && os.Args[2] == "tampered" {
		tampered(filepath.Join(outDir, "tampered_seckeys.csv"))
		return
	}
	if len(os.Args) > 2 && os.Args[2] == "probes" {
		probes()
		return
	}

	keyRows := buildKeygenCorpus()
	writeCSV(filepath.Join(outDir, "keygen_cases.csv"),
		[]string{"seed", "structure", "seckey", "pubkey"}, keyRows)
	fmt.Println("keygen cases:", len(keyRows))

	signRows := buildSignCorpus()
	writeCSV(filepath.Join(outDir, "sign_cases.csv"),
		[]string{"name", "seckey", "pubkey", "message", "ctx", "opt_rand", "state_ctr", "signature"},
		signRows)
	fmt.Println("sign cases:", len(signRows))

	buildVerifyCorpus()
	var rows [][]string
	names := map[string]bool{}
	nValid := 0
	for _, c := range vcases {
		if names[c.name] {
			panic("duplicate case name " + c.name)
		}
		names[c.name] = true
		if c.valid {
			nValid++
		}
		rows = append(rows, []string{c.name, hx(c.pk), hx(c.msg), hx(c.ctx), hx(c.sig), b01(c.valid)})
	}
	writeCSV(filepath.Join(outDir, "verify_cases.csv"),
		[]string{"name", "pubkey", "message", "ctx", "signature", "valid"}, rows)
	fmt.Printf("verify cases: %d (valid %d)\n", len(rows), nValid)
}

// tampered signs with secret keys whose stored fields were altered after
// key generation, to compare how Go and the reference trust the key.
func tampered(path string) {
	k := key("verify", shrincs.ShapeUnbalanced, 3)
	good := k.Serialize()
	type tc struct {
		name string
		off  int
		val  byte
	}
	cases := []tc{
		{"untouched", -1, 0},
		{"slroot_flip", 50, 0},
		{"sfroot_flip", 70, 0},
		{"pkseed_flip", 33, 0},
		{"structure_U3_to_B3", 64, 1},
		{"structure_U3_to_U4", 65, 4},
		{"structure_U3_to_U0", 65, 0},
		{"structure_shape2", 64, 2},
		{"structure_B33", 65, 33},
		{"structure_B65", 65, 65},
	}
	var rows [][]string
	for _, c := range cases {
		sk := clone(good)
		switch {
		case c.off < 0:
		case c.name == "structure_B33" || c.name == "structure_B65":
			sk[64], sk[65] = 1, c.val
		case c.name == "slroot_flip" || c.name == "sfroot_flip" || c.name == "pkseed_flip":
			sk[c.off] ^= 1
		default:
			sk[c.off] = c.val
		}
		for _, ctr := range []string{"0", "3", ""} {
			msg := []byte("tamper")
			out := ""
			p, err := shrincs.ParsePrivateKey(sk)
			if err != nil {
				out = "ERR:" + err.Error()
			} else {
				var opts []shrincs.SignOption
				if ctr != "" {
					v, _ := strconv.ParseUint(ctr, 10, 64)
					opts = append(opts, shrincs.WithStateCounter(v))
				}
				sig, err := p.Sign(msg, nil, opts...)
				if err != nil {
					out = "ERR:" + err.Error()
				} else {
					out = hx(sig)
				}
			}
			rows = append(rows, []string{c.name, hx(sk), hx(msg), ctr, out})
		}
	}
	writeCSV(path, []string{"name", "seckey", "message", "state_ctr", "result"}, rows)
}
